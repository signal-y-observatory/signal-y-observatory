import SpectrumComity

/-! A height orbit lives on one fixed original spectrum. Each step
reads the current band's actual energy, not the full initial E4.
The global fourth and eighth moments remain the cutoff budgets. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity
namespace SpectrumHeightOrbit

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev B (P : Finset G) (j : ℕ) := bandEnergy P j
def cost (P : Finset G) : ℕ := 512*(bucketCount P)^7*P.card^2*E8 P

/-- Every band has its own exact edge/energy relation. If its own
energy is above the size margin, its diagonal can be absorbed. -/
theorem band_edge_margin (P : Finset G) (j : ℕ)
    (hlarge : 4*bucketCount P*P.card^2 < B P j) :
    B P j ≤ bucketCount P*2^(j+1)*(graphPairs P j).card ∧
      2*P.card < (graphPairs P j).card := by
  have hJ : 1≤bucketCount P := by unfold bucketCount; omega
  have he : B P j ≤ bucketCount P*2^(j+1)*(graphPairs P j).card := by
    calc
      _ ≤ 2^(j+1)*(graphPairs P j).card := (band_energy_bounds P j).2
      _ = 1*(2^(j+1)*(graphPairs P j).card) := by simp
      _ ≤ bucketCount P*(2^(j+1)*(graphPairs P j).card) := Nat.mul_le_mul_right _ hJ
      _ = _ := by ring
  have hg : 0<(graphPairs P j).card := by
    by_contra! hn
    have hz : (graphPairs P j).card=0 := by omega
    rw [hz,mul_zero] at he
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hg
  have hb : displacement P a∈band P j := (mem_filter.mp ha).2
  have hr := (mem_filter.mp hb).2.1.trans (multiplicity_le_card P _)
  refine ⟨he,?_⟩
  by_contra! hsmall
  have h : B P j ≤ 4*bucketCount P*P.card^2 := by
    calc
      _ ≤ bucketCount P*2^(j+1)*(graphPairs P j).card := he
      _ = (2*bucketCount P)*(2^j*(graphPairs P j).card) := by rw [pow_succ]; ring
      _ ≤ (2*bucketCount P)*(P.card*(2*P.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hsmall)
      _ = _ := by ring
  exact (Nat.not_le_of_lt hlarge) h

theorem band_mass (P : Finset G) (j : ℕ)
    (hlarge : 4*bucketCount P*P.card^2 < B P j) :
    0<offDiagonal P j ∧
      (B P j)^4 ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 := by
  obtain ⟨he,hg⟩ := band_edge_margin P j hlarge
  have h := off_diagonal_absorb P j hg.le
  refine ⟨off_diagonal_positive P j hg,?_⟩
  calc
    _ ≤ (bucketCount P*2^(j+1)*(graphPairs P j).card)^4 := Nat.pow_le_pow_left he 4
    _ = (16*(bucketCount P)^4*(2^j)^4)*((graphPairs P j).card^2)^2 := by rw [pow_succ]; ring
    _ ≤ (16*(bucketCount P)^4*(2^j)^4)*(2*P.card*offDiagonal P j)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

theorem band_overlap_lower (P : Finset G) (j k : ℕ)
    (hlarge : 4*bucketCount P*P.card^2 < B P j)
    (hm : offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card) :
    (B P j)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k := by
  calc
    _ ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 :=
      (band_mass P j hlarge).2
    _ = (64*(bucketCount P)^4*P.card^2)*((2^j)^4*(offDiagonal P j)^2) := by ring
    _ ≤ (64*(bucketCount P)^4*P.card^2)*(4*(bucketCount P)^2*2^k*P.card^2*E8 P) :=
      Nat.mul_le_mul_left _ (overlap_mass_pair_ceiling P j k hm)
    _ = _ := by ring

/-- The image-to-next-band energy handoff also uses the current band's
energy, not the initial full fourth moment. -/
theorem band_energy_handoff (P : Finset G) (j k U l : ℕ)
    (hlarge : 4*bucketCount P*P.card^2<B P j)
    (hm : offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card)
    (hR : (recovered P j k).card≤2*bucketCount P*(refined P j k U l).card) :
    (B P j)^4≤cost P*B P l := by
  have hmass := Nat.pow_le_pow_left hm 2
  have hK : (2^j)^4*(offDiagonal P j)^2≤8*(bucketCount P)^3*E8 P*B P l := by
    calc
      _ ≤ (2^j)^4*(bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 :=
        Nat.mul_le_mul_left _ hmass
      _ = (4*(bucketCount P)^2*(2^k)^2)*((2^j)^4*(overlapBand P j k).card^2) := by rw [pow_succ]; ring
      _ ≤ (4*(bucketCount P)^2*(2^k)^2)*((recovered P j k).card*E8 P) :=
        Nat.mul_le_mul_left _ (recovered_image_bound P j k)
      _ ≤ (4*(bucketCount P)^2*(2^k)^2)*((2*bucketCount P*(refined P j k U l).card)*E8 P) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
      _ = (8*(bucketCount P)^3*E8 P)*((2^k)^2*(refined P j k U l).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (recovered_band_charge P j k U l)
  calc
    _ ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 := (band_mass P j hlarge).2
    _ = (64*(bucketCount P)^4*P.card^2)*((2^j)^4*(offDiagonal P j)^2) := by ring
    _ ≤ (64*(bucketCount P)^4*P.card^2)*(8*(bucketCount P)^3*E8 P*B P l) :=
      Nat.mul_le_mul_left _ hK
    _ = _ := by unfold cost; ring

def substantial (P : Finset G) (j k b : ℕ) : Prop :=
  (2^b)^2*(B P j)^4 <
    512*(bucketCount P)^6*P.card^2*E4 P*E8 P*(2^k)^2

/-- The cutoff may be any dyadic height b at or below j.
On descent, the successor lies strictly below b and preserves the
explicit band-energy budget. Otherwise the comparison is substantial
at that same cutoff. -/
theorem bounded_step (P : Finset G) (j b : ℕ) (_hb : b≤j)
    (hp : 0<P.card) (hlarge : 4*bucketCount P*P.card^2<B P j) :
    ∃ k∈range (bucketCount P),
      0<offDiagonal P j ∧
      offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
      (B P j)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
      (substantial P j k b ∨
        ∃ l<b, (refined P j k (2^b) l).Nonempty ∧
          (recovered P j k).card≤2*bucketCount P*(refined P j k (2^b) l).card ∧
          (B P j)^4≤cost P*B P l) := by
  obtain ⟨k,hk,_,hm⟩ := popular_overlap P j
  obtain ⟨hpos,henergy⟩ := band_mass P j hlarge
  refine ⟨k,hk,hpos,hm,band_overlap_lower P j k hlarge hm,?_⟩
  by_cases hcut : 512*(bucketCount P)^6*P.card^2*E4 P*E8 P*(2^k)^2≤
      (2^b)^2*(B P j)^4
  · right
    have hS : (overlapBand P j k).Nonempty := by
      apply card_pos.mp
      by_contra! hn
      have hz : (overlapBand P j k).card=0 := by omega
      rw [hz,mul_zero] at hm
      omega
    have hD : (recovered P j k).Nonempty := by
      obtain ⟨p,hp⟩ := hS
      exact ⟨PopularDifferenceEnergy.diff p,mem_image.mpr ⟨p,hp,rfl⟩⟩
    have hE : 0<E8 P := by
      have hh : (2^j)^4*(overlapBand P j k).card^2≤(recovered P j k).card*E8 P :=
        recovered_image_bound P j k
      have hn : 0<(2^j)^4*(overlapBand P j k).card^2 :=
        Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (card_pos.mpr hS))
      by_contra! hzero
      have hz : E8 P=0 := by omega
      rw [hz,mul_zero] at hh
      omega
    have hU : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
    let F := 64*(bucketCount P)^4*P.card^2
    have hF : 0<F := by
      unfold F
      have hJ : 0<bucketCount P := by unfold bucketCount; omega
      positivity
    have hc : 2*E4 P*E8 P*(bucketCount P*2^(k+1))^2 ≤
        (2^b)^2*((2^j)^4*(offDiagonal P j)^2) := by
      refine Nat.le_of_mul_le_mul_left (c:=F) ?_ hF
      calc
        _ = 512*(bucketCount P)^6*P.card^2*E4 P*E8 P*(2^k)^2 := by unfold F; rw [pow_succ]; ring
        _ ≤ (2^b)^2*(B P j)^4 := hcut
        _ ≤ (2^b)^2*(64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2) :=
          Nat.mul_le_mul_left _ henergy
        _ = _ := by unfold F; ring
    have hJq : 0<(bucketCount P*2^(k+1))^2 :=
      Nat.pow_pos (Nat.mul_pos (by unfold bucketCount; omega) (Nat.pow_pos (by decide)))
    have hI : 2*E4 P*E8 P≤(2^b)^2*((2^j)^4*(overlapBand P j k).card^2) := by
      refine Nat.le_of_mul_le_mul_right (c:=(bucketCount P*2^(k+1))^2) ?_ hJq
      calc
        _ ≤ (2^b)^2*((2^j)^4*(offDiagonal P j)^2) := hc
        _ ≤ (2^b)^2*((2^j)^4*(bucketCount P*2^(k+1)*(overlapBand P j k).card)^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2))
        _ = _ := by ring
    have hbudget := image_cutoff P j k (2^b) hE hI
    obtain ⟨l,hl,hcard,hbounds⟩ := refined_selection P j k (2^b) hU hbudget
    have hn : (refined P j k (2^b) l).Nonempty := by
      apply card_pos.mp
      by_contra! hz
      have hzero : (refined P j k (2^b) l).card=0 := by omega
      rw [hzero,mul_zero] at hcard
      exact (Nat.not_le_of_lt (card_pos.mpr hD)) hcard
    obtain ⟨d,hd⟩ := hn
    have hvals := hbounds d hd
    have hpows : 2^l < 2^b :=
      lt_of_le_of_lt hvals.2.2.2.2.1 hvals.2.2.2.1
    have hlb : l<b := by
      by_contra! h
      exact (Nat.not_le_of_lt hpows) (Nat.pow_le_pow_right (by decide : 0<2) h)
    exact ⟨l,hlb,⟨d,hd⟩,hcard,band_energy_handoff P j k (2^b) l hlarge hm hcard⟩
  · left
    exact lt_of_not_ge hcut

#print axioms band_edge_margin
#print axioms band_mass
#print axioms band_overlap_lower
#print axioms band_energy_handoff
#print axioms bounded_step

/-! The recursion keeps intermediate band addresses and the recovered
witness at each step; its termination proof does not declare that a
failed energy margin is a successful overlap. -/

/-- An admitted descent has a particular overlap class and nonempty
recovered band, with the original-spectrum energy charge. -/
def descentEdge (P : Finset G) (gap j l : ℕ) : Prop :=
  ∃ k∈range (bucketCount P),
    0<offDiagonal P j ∧
    offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
    (B P j)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
    l<j-gap ∧ (refined P j k (2^(j-gap)) l).Nonempty ∧
    (recovered P j k).card≤2*bucketCount P*(refined P j k (2^(j-gap)) l).card ∧
    (B P j)^4≤cost P*B P l

def terminalOverlap (P : Finset G) (gap j : ℕ) : Prop :=
  ∃ k∈range (bucketCount P),
    0<offDiagonal P j ∧
    offDiagonal P j≤bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
    (B P j)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
    substantial P j k (j-gap)

theorem orbit_choice (P : Finset G) (gap j : ℕ) (hp : 0<P.card)
    (hlarge : 4*bucketCount P*P.card^2<B P j) :
    terminalOverlap P gap j ∨ ∃ l, descentEdge P gap j l := by
  obtain ⟨k,hk,hpos,hm,hlow,halt⟩ :=
    bounded_step P j (j-gap) (Nat.sub_le _ _) hp hlarge
  rcases halt with h|⟨l,hl,hn,hc,he⟩
  · exact Or.inl ⟨k,hk,hpos,hm,hlow,h⟩
  · exact Or.inr ⟨l,k,hk,hpos,hm,hlow,hl,hn,hc,he⟩

/-- t records the actual number of admitted descending movements. -/
inductive Orbit (P : Finset G) (gap : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stay (j : ℕ) : Orbit P gap j 0 j
  | step {j l t z : ℕ} : descentEdge P gap j l → Orbit P gap l t z →
      Orbit P gap j (t+1) z

theorem orbit_height {P : Finset G} {gap j t z : ℕ} (h : Orbit P gap j t z) :
    z+(gap+1)*t≤j := by
  induction h with
  | stay j => simp
  | @step j l t z he ho ih =>
    obtain ⟨k,hk,hpos,hm,hlow,hl,hn,hc,hE⟩ := he
    rw [Nat.mul_succ]
    omega

/-- The multiplicative ambiguity charge over t steps is the exact
geometric sum 1+4+...+4^(t-1). Use recursion to avoid division. -/
def loss : ℕ → ℕ
  | 0 => 0
  | t+1 => 4*loss t+1

theorem loss_identity (t : ℕ) : 3*loss t+1=4^t := by
  induction t with
  | zero => simp [loss]
  | succ t ih =>
    rw [loss,pow_succ,←ih]
    omega

theorem loss_succ_add (t : ℕ) : loss (t+1)=4^t+loss t := by
  rw [←loss_identity t,loss]
  omega

/-- Recover the exact energy charge along the actual descending path.
No restart at the original E4 is used at an intermediate height. -/
theorem orbit_energy {P : Finset G} {gap j t z : ℕ} (h : Orbit P gap j t z) :
    (B P j)^(4^t)≤(cost P)^(loss t)*B P z := by
  induction h with
  | stay j => simp [loss]
  | @step j l t z he ho ih =>
    obtain ⟨k,hk,hpos,hm,hlow,hl,hn,hc,hE⟩ := he
    calc
      _ = ((B P j)^4)^(4^t) := by rw [pow_succ,mul_comm (4^t) 4,pow_mul]
      _ ≤ (cost P*B P l)^(4^t) := Nat.pow_le_pow_left hE _
      _ = (cost P)^(4^t)*(B P l)^(4^t) := mul_pow _ _ _
      _ ≤ (cost P)^(4^t)*((cost P)^(loss t)*B P z) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by rw [←mul_assoc,←pow_add,←loss_succ_add]

theorem orbit_margin {P : Finset G} {gap j t z : ℕ} (h : Orbit P gap j t z)
    (hsafe : (cost P)^(loss t)*(4*bucketCount P*P.card^2) < (B P j)^(4^t)) :
    4*bucketCount P*P.card^2<B P z := by
  by_contra! hsmall
  exact (Nat.not_le_of_lt hsafe)
    ((orbit_energy h).trans (Nat.mul_le_mul_left _ hsmall))

/-- Finite orbit terminates at an explicitly identified gate.
A failed margin is returned as a failure to proceed, not as comity. -/
theorem orbit_until_gate (P : Finset G) (gap j : ℕ) (hp : 0<P.card) :
    ∃ t z, Orbit P gap j t z ∧
      (B P z≤4*bucketCount P*P.card^2 ∨ terminalOverlap P gap z) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : B P j≤4*bucketCount P*P.card^2
    · exact ⟨0,j,Orbit.stay j,Or.inl h⟩
    · rcases orbit_choice P gap j hp (lt_of_not_ge h) with hterm|⟨l,hl⟩
      · exact ⟨0,j,Orbit.stay j,Or.inr hterm⟩
      · have hlt : l<j := by
          obtain ⟨k,hk,hpos,hm,hlow,hlt,hn,hc,hE⟩ := hl
          omega
        obtain ⟨t,z,ho,hgate⟩ := ih l hlt
        exact ⟨t+1,z,Orbit.step hl ho,hgate⟩

/-- A single explicit inequality for every feasible round rules out
margin exhaustion. The original spectrum then reaches the substantial
overlap gate within the bound on the number of height reductions. -/
theorem orbit_to_comity (P : Finset G) (gap j : ℕ) (hp : 0<P.card)
    (hbudget : ∀ t : ℕ, (gap+1)*t≤j →
      (cost P)^(loss t)*(4*bucketCount P*P.card^2)<(B P j)^(4^t)) :
    ∃ t z, Orbit P gap j t z ∧ z+(gap+1)*t≤j ∧
      (B P j)^(4^t)≤(cost P)^(loss t)*B P z ∧ terminalOverlap P gap z := by
  obtain ⟨t,z,ho,hgate⟩ := orbit_until_gate P gap j hp
  have hh := orbit_height ho
  have hb := hbudget t (by omega)
  have hm := orbit_margin ho hb
  refine ⟨t,z,ho,hh,orbit_energy ho,?_⟩
  rcases hgate with h|h
  · exact False.elim ((Nat.not_le_of_lt hm) h)
  · exact h

#print axioms orbit_choice
#print axioms orbit_height
#print axioms loss_identity
#print axioms orbit_energy
#print axioms orbit_margin
#print axioms orbit_until_gate
#print axioms orbit_to_comity

end SpectrumHeightOrbit
