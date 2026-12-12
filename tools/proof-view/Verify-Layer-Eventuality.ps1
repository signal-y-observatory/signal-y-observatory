[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
Push-Location -LiteralPath $repo
try {
    $revision = (& git rev-parse HEAD).Trim()
    if ($LASTEXITCODE -ne 0 -or $revision -notmatch '^[0-9a-f]{40}$') { throw 'Cannot identify checkout revision.' }
    $status = @(& git status --porcelain)
    if ($LASTEXITCODE -ne 0 -or $status.Count) { throw 'This verification record requires a clean checkout.' }

    # The viewer reads these exact public blobs, not the working copies.
    $readmeBase = '6e8a97c493778cee6757c35e710ab6726f62f858'
    foreach ($source in @('README.md', 'SignalY/Recovery.lean')) {
        & git --no-replace-objects cat-file -e ('{0}:{1}' -f $readmeBase, $source)
        if ($LASTEXITCODE -ne 0) {
            throw "Public README pin needs $source from $readmeBase. Fetch full main history and retry."
        }
    }

    $suffix = '{0}-{1}' -f [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssfffZ'), $PID
    $bundle = Join-Path '.lake/build/proof-view' "layer-evidence-$suffix"
    New-Item -ItemType Directory -Path $bundle -Force | Out-Null
    $checks = [Collections.Generic.List[object]]::new()

    function Invoke-RecordedCheck {
        param([string]$Name, [string]$Program, [string[]]$Arguments, [string[]]$Expected)
        $log = Join-Path $bundle "$Name.log"
        $timer = [Diagnostics.Stopwatch]::StartNew()
        # Native tools may put ordinary build progress on stderr on Windows.
        $previous = $ErrorActionPreference
        $ErrorActionPreference = 'Continue'
        try {
            & $Program @Arguments 2>&1 | ForEach-Object { [string]$_ } | Tee-Object -FilePath $log | Write-Host
            $exit = $LASTEXITCODE
        } finally {
            $ErrorActionPreference = $previous
        }
        $timer.Stop()
        if ($exit -ne 0) { throw "$Name exited $exit; no final receipt was written. See $log." }
        foreach ($marker in $Expected) {
            if (!(Select-String -LiteralPath $log -SimpleMatch -Quiet -Pattern $marker)) {
                throw "$Name did not return '$marker'; no final receipt was written. See $log."
            }
        }
        $checks.Add([ordered]@{
            name = $Name
            command = $Program + ' ' + ($Arguments -join ' ')
            markers = @($Expected)
            elapsed_ms = $timer.ElapsedMilliseconds
            log = "$Name.log"
            sha256 = (Get-FileHash -LiteralPath $log -Algorithm SHA256).Hash.ToLowerInvariant()
        })
    }

    Invoke-RecordedCheck -Name lean_build -Program lake -Arguments @('build','+SignalY.ProofViewEventuality','+SignalY.ProofViewNestedGate','+SignalY.ProofViewSignedFiber','+SignalY.RepositoryRecoveryCase','+SignalY.ProofViewRepositoryProjection') -Expected 'Build completed successfully'
    $modulePaths = @('SignalY/ProofViewEventuality','SignalY/ProofViewNestedGate','SignalY/ProofViewManuscriptLink','SignalY/ProofViewSignedWindow','SignalY/ProofViewSignedFiber','SignalY/RepositoryRecoveryCase','SignalY/ProofViewRepositoryProjection') | ForEach-Object {
        ".lake/build/lib/lean/$_.olean"
    }
    $modules = [ordered]@{}
    foreach ($m in $modulePaths) {
        $modules[$m] = (Get-FileHash -LiteralPath $m -Algorithm SHA256).Hash.ToLowerInvariant()
    }

    foreach ($spec in @(
        @{name='same_parent'; file='alias_drill.lean'; marker='ALIAS DRILL PASSED'},
        @{name='route_chain'; file='route_chain_drill.lean'; marker='ROUTE CHAIN PASSED'}
    )) {
        Invoke-RecordedCheck -Name $spec.name -Program lake -Arguments @('env','lean','--trust=0',"tools/proof-view/$($spec.file)") -Expected $spec.marker
    }

    Invoke-RecordedCheck -Name signed_window_lean -Program lake -Arguments @('env','lean','--trust=0','SignalY/ProofViewSignedWindow.lean') -Expected 'SIGNED WINDOW PASSED:'

    Invoke-RecordedCheck -Name signed_fiber_lean -Program lake -Arguments @('env','lean','--trust=0','SignalY/ProofViewSignedFiber.lean') -Expected 'SIGNED FIBER PASSED:'

    $cargo = @('test','--locked','--manifest-path','rust/Cargo.toml','--target-dir','rust/target/layer-evidence','--bin','proof_view')
    Invoke-RecordedCheck -Name rust_regular -Program cargo -Arguments $cargo -Expected 'test result: ok.'
    $cases = [ordered]@{
        live_witness_gate_forms_only_the_checked_layer = 'PROVED: Finite layer formed for A=4, B=1.'
        reverse_candidate_cannot_replace_the_retained_word = 'GATED: 121 is not the retained source 202.'
        reverse_nested_pairs_keep_both_witnesses = 'PROVED: Nested finite layer 202 -> 40 -> 13.'
        withheld_replay_stops_before_the_selected_move = 'GATED at move 2 (withheld). Checked prefix: 202 -> 40.'
        signed_intake_keeps_integers_and_word_codes_separate = @(
            'signed 81 0 0: candidate 0, word 121, parent 0, formed false',
            'signed 81 0 81: candidate 81, word 202, parent 0, formed true',
            'signed 81 1 81: candidate 81, word 202, parent 0, formed false',
            'signed -81 0 -81: candidate -81, word 40, parent 0, formed true',
            'Compatible with held parent: -81, 0, 81',
            'Compatible with held parent: -80, 1, 82',
            'Compatible with held parent: -121, -40, 41',
            'Compatible with held parent: -41, 40, 121',
            'signed-parent 0 | no witness: GATED NO WITNESS, compatible [-81, 0, 81]',
            'signed-parent -40: GATED NO WITNESS, compatible [-121, -40, 41]',
            'signed-parent 40: GATED NO WITNESS, compatible [-41, 40, 121]'
        )
        signed_parent_archive_reopens_gated_without_rewriting = 'PARENT ARCHIVE PASSED:'
        terminal_eventuality_writes_bound_receipts = @()
        registered_handoffs_windows_viewer = @()
        readme_claim_windows_receipt = @(
            "README_REF|$readmeBase|README.md:358",
            'VERDICT|parent=4|retained=4|substitute=13|GATED',
            'ADDRESS|exact|Ok(())',
            'ADDRESS|absent|Err("Missing or unreadable source: SignalY/Recovery.lean Lean was not run.")',
            'ADDRESS|substituted|Err("Changed input: SignalY/Recovery.lean; Lean was not run.")',
            'ADDRESS|restored|Ok(())'
        )
    }
    foreach ($case in $cases.GetEnumerator()) {
        Invoke-RecordedCheck -Name $case.Key -Program cargo -Arguments ($cargo + @($case.Key,'--','--ignored','--nocapture')) -Expected (@($case.Value) + @('test result: ok. 1 passed;'))
    }

    foreach ($m in $modulePaths) {
        if ((Get-FileHash -LiteralPath $m -Algorithm SHA256).Hash.ToLowerInvariant() -cne $modules[$m]) {
            throw 'A compiled Lean artifact changed during verification; no final receipt was written.'
        }
    }
    $final = @(& git status --porcelain)
    if ($LASTEXITCODE -ne 0 -or $final.Count -or (& git rev-parse HEAD).Trim() -cne $revision) {
        throw 'Checkout changed during verification; no final receipt was written.'
    }
    $record = [ordered]@{
        schema = 'signal-y-layer-evidence-v2'
        revision = $revision
        toolchain = (Get-Content lean-toolchain -Raw).Trim()
        scope = 'Finite ternary layer formation, exact witness, nested replay and bounded signed-window encoding in Lean, and Windows terminal checks through the Rust viewer.'
        excluded = @('Arbitrary observations or proof of their encodings','Signed coordinates outside the stated windows; displacement preservation after truncation','Lean/Rust semantic equivalence','Manuscript-wide certification','Independent academic or empirical validation')
        public_readme_pin = [ordered]@{ revision = $readmeBase; path = 'README.md'; line = 358 }
        compiled_artifacts = $modules
        checks = @($checks.ToArray())
    }
    $receipt = Join-Path $bundle 'receipt.json'
    [IO.File]::WriteAllText((Join-Path $repo $receipt),($record | ConvertTo-Json -Depth 8)+[Environment]::NewLine,[Text.UTF8Encoding]::new($false))
    Write-Host "LAYER EVIDENCE VERIFIED: $receipt"
} finally { Pop-Location }
