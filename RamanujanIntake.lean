import SignalY

namespace RamanujanIntake
-- f(a,b) = sum over n in Z of a^B * b^A.
-- Twice the triangular exponents, avoiding division in the carrier.
def twiceA (n : Int) : Int := n * (n - 1)
def twiceB (n : Int) : Int := n * (n + 1)

theorem affine (n : Int) : twiceB n - twiceA n = 2*n := by
  simp [twiceA, twiceB, Int.mul_add, Int.mul_sub]
  omega

theorem fold (n : Int) : twiceA (n + 1) = twiceB n := by
  simp [twiceA, twiceB, Int.mul_comm]


-- Formula 2: psi(q) = sum over n >= 0 of q^(n*(n+1)/2).
def twicePsiExponent (n : Int) : Int := twiceB n

theorem psi_step (n : Int) : twicePsiExponent (n+1) - twicePsiExponent n = 2*(n+1) := by
  unfold twicePsiExponent
  rw [<- fold n]
  exact affine (n+1)

-- Formula 3: phi(q) = sum over n in Z of q^(n*n).
def squareExponent (n : Int) : Int := n*n

theorem square_from_theta (n : Int) : twiceA n + twiceB n = 2 * squareExponent n := by
  simp [twiceA, twiceB, squareExponent, Int.mul_add, Int.mul_sub]
  omega

theorem square_step (n : Int) : squareExponent (n+1) - squareExponent n = 2*n+1 := by
  simp [squareExponent, Int.add_mul, Int.mul_add]
  omega

-- Formula 4: f(-q) = sum over n in Z of (-1)^n q^(n*(3*n-1)/2).
-- Reuse the square and triangular exponent carriers.
def twicePentagonalA (n : Int) : Int := 2 * squareExponent n + twiceA n
def twicePentagonalB (n : Int) : Int := 2 * squareExponent n + twiceB n

theorem pentagonal_affine (n : Int) : twicePentagonalB n - twicePentagonalA n = 2*n := by
  unfold twicePentagonalA twicePentagonalB
  have h := affine n
  omega

theorem pentagonal_fold (n : Int) : twicePentagonalA (n+1) - twicePentagonalB n = 2*(2*n+1) := by
  unfold twicePentagonalA twicePentagonalB
  have h := fold n
  have k := square_step n
  omega

-- Formula 5: p(5*n+4) = 0 mod 5. Input carrier only; partition theorem pending.
def partitionIndex5 (n : Nat) : Nat := 5*n+4

theorem partition5_step (n : Nat) : partitionIndex5 (n+1) - partitionIndex5 n = 5 := by
  unfold partitionIndex5
  omega

theorem partition5_residue (n : Nat) : partitionIndex5 n % 5 = 4 := by
  unfold partitionIndex5
  omega

theorem partition5_recover (n : Nat) : partitionIndex5 n / 5 = n := by
  unfold partitionIndex5
  omega

theorem partition5_exact (x : Nat) : (Exists fun n => partitionIndex5 n = x) <-> x % 5 = 4 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    rw [← hn]
    exact partition5_residue n
  · intro h
    refine ⟨x / 5, ?_⟩
    unfold partitionIndex5
    omega

-- Formula 6: p(7*n+5) = 0 mod 7. Input carrier only.
def partitionIndex7 (n : Nat) : Nat := 7*n+5

theorem partition7_step (n : Nat) : partitionIndex7 (n+1) - partitionIndex7 n = 7 := by
  unfold partitionIndex7
  omega

theorem partition7_residue (n : Nat) : partitionIndex7 n % 7 = 5 := by
  unfold partitionIndex7
  omega

theorem partition7_recover (n : Nat) : partitionIndex7 n / 7 = n := by
  unfold partitionIndex7
  omega

theorem partition7_exact (x : Nat) : (Exists fun n => partitionIndex7 n = x) <-> x % 7 = 5 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    rw [← hn]
    exact partition7_residue n
  · intro h
    refine ⟨x / 7, ?_⟩
    unfold partitionIndex7
    omega

-- Shared residue carrier for partition congruence inputs.
def residueIndex (m c n : Nat) : Nat := m*n+c

theorem residueIndex_step (m c n : Nat) : residueIndex m c (n+1) - residueIndex m c n = m := by
  simp [residueIndex, Nat.mul_add]
  omega

theorem residueIndex_mod (m c n : Nat) (h : c < m) : residueIndex m c n % m = c := by
  simp [residueIndex, Nat.mul_comm m n, Nat.add_mod, Nat.mod_eq_of_lt h]

-- Formula 7: p(11*n+6) = 0 mod 11 (output theorem pending).
def partitionIndex11 := residueIndex 11 6
 theorem partition11_step (n : Nat) : partitionIndex11 (n+1) - partitionIndex11 n = 11 := residueIndex_step 11 6 n
 theorem partition11_residue (n : Nat) : partitionIndex11 n % 11 = 6 := residueIndex_mod 11 6 n (by decide)
 theorem partition11_recover (n : Nat) : partitionIndex11 n / 11 = n := by
  unfold partitionIndex11 residueIndex
  omega
 theorem partition11_exact (x : Nat) : (Exists fun n => partitionIndex11 n = x) <-> x % 11 = 6 := by
  constructor
  · rintro ⟨n, rfl⟩
    exact partition11_residue n
  · intro h
    refine ⟨x / 11, ?_⟩
    unfold partitionIndex11 residueIndex
    omega

-- Formula 11: even/odd theta dissection, input index carrier.
theorem theta_parity (n : Int) : n = 2*(n/2) + n%2 := by omega

-- Formula 12: general theta dissection, input index carrier.
theorem theta_dissection (n m : Nat) : n = m*(n/m) + n%m := by
  exact (Nat.mod_add_div n m).symm.trans (Nat.add_comm _ _)

theorem theta_shiftA (n k : Int) : twiceA (n+k) - twiceA n = n*k+n*k + k*(k-1) := by
  simp [twiceA, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

-- Triple product paired exponents, not product identity.
theorem triple_pair (n : Int) : (n-1)-n = -1 ∧ n-(n-1)=1 := by omega

theorem theta_reverse (n : Int) : twiceA (-n) = twiceB n := by
  simp [twiceA, twiceB, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]

-- Nested dissection, derived extension.
theorem nested_index (m l t i j : Nat) : m*(l*t+i)+j = m*l*t+m*i+j := by simp [Nat.mul_add, Nat.mul_assoc]

-- Odd square branch of phi dissection.
theorem odd_square (k : Int) : squareExponent (2*k+1) = 4*k*(k+1)+1 := by
  simp [squareExponent, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

-- psi(q)^2 = phi(q)*psi(q^2): complementary index parity.
theorem psi_pair_parity (u v : Int) : (u+v+1)%2 ≠ (u-v)%2 := by omega

-- Rogers-Ramanujan continued fraction: exponent stride.
theorem rr_tail_stride (n : Int) : n+1-n=1 := by omega

-- First Rogers-Ramanujan product residue pair.
theorem rr_first (n : Nat) : (5*n+1)%5=1 ∧ (5*n+4)%5=4 := by omega

-- Second Rogers-Ramanujan product residue pair.
theorem rr_second (n : Nat) : (5*n+2)%5=2 ∧ (5*n+3)%5=3 := by omega

-- Rogers-Ramanujan quotient: pair movement preserves sum.
theorem rr_pair_move (n : Int) : (5*n+2)-(5*n+1)=1 ∧ (5*n+3)-(5*n+4) = -1 ∧ (5*n+2)+(5*n+3)=(5*n+1)+(5*n+4) := by omega

-- Delta product exponent movement for a single factor.
theorem delta_factor_step (n k : Nat) : n*(k+1)-n*k=n := by simp [Nat.mul_add]

-- Tau prime-power recurrence, algebraic recovery relation only.
theorem tau_recurrence_relation (a b x y z : Int) (h : z=a*x-b*y) : a*x-z=b*y := by omega

-- Tau prime-square correction, specialization of recurrence.
theorem tau_square_relation (a b z : Int) (h : z=a*a-b) : a*a-z=b := by omega

-- Tau congruence modulo 691: conditional quotient carrier.
theorem tau691_carrier (a k : Int) : (a+691*k)%691=a%691 := by omega

-- Entry 27 conditional or index carrier only
theorem differentialP_carrier (p q dp : Int) (h : 12*dp=p*p-q) : q+12*dp=p*p := by omega

-- Entry 28 conditional or index carrier only
theorem differentialQ_carrier (p q r dq : Int) (h : 3*dq=p*q-r) : r+3*dq=p*q := by omega

-- Entry 29 conditional or index carrier only
theorem differentialR_carrier (p q r dr : Int) (h : 2*dr=p*r-q*q) : q*q+2*dr=p*r := by omega

-- Entry 30 conditional or index carrier only
theorem discriminant_carrier (q r d : Int) (h : q*q*q-r*r=1728*d) : r*r+1728*d=q*q*q := by omega

-- Entry 37 conditional or index carrier only
theorem partition25_carrier (n : Nat) : residueIndex 25 24 n % 25=24 := residueIndex_mod 25 24 n (by decide)

-- Entry 38 conditional or index carrier only
theorem partition49_carrier (n : Nat) : residueIndex 49 47 n % 49=47 := residueIndex_mod 49 47 n (by decide)

-- Entry 39 conditional or index carrier only
theorem partition121_carrier (n : Nat) : residueIndex 121 116 n % 121=116 := residueIndex_mod 121 116 n (by decide)

-- Entry 40 conditional or index carrier only
theorem partition_offsets : (24*24-1)%25=0 ∧ (24*47-1)%49=0 ∧ (24*116-1)%121=0 := by decide

-- Entry 31 partial arithmetic carrier
theorem convolution_complement (n k : Nat) (h : k ≤ n) : k+(n-k)=n := by omega

-- Entry 33 partial arithmetic carrier
theorem partition_weight_step (w k j : Nat) : w+k*(j+1)=w+k*j+k := by simp [Nat.mul_add, Nat.add_assoc]

-- Entry 34 partial arithmetic carrier
theorem partition5_scaled (x : Int) : (5*x)%5=0 := by omega

-- Entry 35 partial arithmetic carrier
theorem partition7_scaled (x y : Int) : (7*x+49*y)%7=0 := by omega

-- Entry 41 partial arithmetic carrier
theorem lift_residue (m r t : Nat) (h : r < m) : (m*t+r)%m=r := residueIndex_mod m r t h

-- Entry 42 partial arithmetic carrier
theorem periodic_index (n q : Nat) : (n+q)%q=n%q := by simp

-- Entry 43 partial arithmetic carrier
theorem prime_residue_values (p : Int) : (p-1)-(-1)=p := by omega

-- Entry 44 partial arithmetic carrier
theorem prime_power_values (p b : Int) : b*(p-1)-(-b)=b*p := by simp [Int.mul_sub]

-- Entry 50 partial arithmetic carrier
theorem pochhammer_exponent (n : Nat) : n+1-n=1 := by omega

-- Entry 52 partial arithmetic carrier
theorem pi_linear_weight (n : Int) : (1103+26390*(n+1))-(1103+26390*n)=26390 := by omega

-- Shared exact membership and quotient recovery for positive fixed moduli.
theorem residueIndex_recovery (m c n : Nat) (h : c < m) : residueIndex m c n / m = n := by
  unfold residueIndex
  rw [Nat.add_comm]
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt h]
  simp

theorem residueIndex_membership (m c x : Nat) (h : c < m) : (Exists fun n => residueIndex m c n = x) ↔ x%m=c := by
  constructor
  · rintro ⟨n,rfl⟩
    exact residueIndex_mod m c n h
  · intro hx
    refine ⟨x/m, ?_⟩
    unfold residueIndex
    have he := Nat.mod_add_div x m
    rw [hx] at he
    omega
-- Bind existing exact-subset kernel without changing the original modulus.
theorem residueIndex_injective (m c : Nat) (h : c < m) (a b : Nat) (e : residueIndex m c a = residueIndex m c b) : a=b := by
  have he := congrArg (fun x : Nat => x/m) e
  simpa only [residueIndex_recovery m c a h, residueIndex_recovery m c b h] using he

theorem residue_exact_kernel (m c : Nat) (h : c < m) (s : Nat -> Prop) (n : Nat) : Growth.image (residueIndex m c) s (residueIndex m c n) ↔ s n :=
  Growth.recover (residueIndex m c) (residueIndex_injective m c h) s n

theorem residue_word_recovery (m c n : Nat) : SignalY.Recovery.encode (SignalY.FastWidth.width (residueIndex m c n)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (residueIndex m c n)) (residueIndex m c n)) = residueIndex m c n :=
  SignalY.FastRecovery.exact_recovery _
-- Existing ternary observation retains the original integer and its arithmetic residue.
theorem residue_observation (m c n : Nat) (h : c < m) :
    let z := residueIndex m c n
    let w := SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width z) z
    let b := SignalY.Recovery.encode (SignalY.FastWidth.width z) w
    b % m = c ∧ b / m = n := by
  dsimp only
  rw [residue_word_recovery m c n]
  exact ⟨residueIndex_mod m c n h, residueIndex_recovery m c n h⟩

-- Affine displacement of the same recovered integer.
theorem residue_affine_lock (m c n : Nat) : residueIndex m c n - m*n = c := by
  unfold residueIndex
  omega
-- Reuse existing cylinder projection, preserving the original full integer separately.
theorem residue_cylinder_observation (m c i n k : Nat) :
    SignalY.Recovery.encode n (SignalY.Recovery.truncate n k (SignalY.Recovery.decode (k+n) (residueIndex m c i))) = residueIndex m c i % 3^n := by
  rw [SignalY.Recovery.truncate_decode, SignalY.Recovery.encode_decode_mod]

theorem residue_partition_instances (n : Nat) :
    residueIndex 5 4 n / 5 = n ∧ residueIndex 7 5 n / 7 = n ∧ residueIndex 11 6 n / 11 = n :=
  ⟨residueIndex_recovery 5 4 n (by decide), residueIndex_recovery 7 5 n (by decide), residueIndex_recovery 11 6 n (by decide)⟩
-- Combined witness for the same retained index, using existing kernels.
theorem partition_index_cycle (m c i n k : Nat) (h : c < m) (s : Nat -> Prop) :
    residueIndex m c i - m*i = c ∧
    (Growth.image (residueIndex m c) s (residueIndex m c i) ↔ s i) ∧
    SignalY.Recovery.encode n (SignalY.Recovery.truncate n k (SignalY.Recovery.decode (k+n) (residueIndex m c i))) = residueIndex m c i % 3^n ∧
    residueIndex m c i / m = i :=
  ⟨residue_affine_lock m c i, residue_exact_kernel m c h s i, residue_cylinder_observation m c i n k, residueIndex_recovery m c i h⟩
#print axioms partition_index_cycle
-- Theta exponent pair: recover the original index from its displacement.
theorem theta_pair_injective (a b : Int) (h : (twiceA a, twiceB a) = (twiceA b, twiceB b)) : a=b := by
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  have h1 := affine a
  have h2 := affine b
  change twiceA a = twiceA b at ha
  change twiceB a = twiceB b at hb
  omega

theorem theta_exact_kernel (s : Int -> Prop) (n : Int) : Growth.image (fun x => (twiceA x, twiceB x)) s (twiceA n, twiceB n) ↔ s n :=
  Growth.recover _ theta_pair_injective s n

theorem theta_pair_recovery (n : Int) : (twiceB n - twiceA n)/2 = n := by
  rw [affine]
  omega
-- Fold theta index by an arbitrary positive stride, retaining its residue.
theorem theta_residue_fold (m c k : Nat) (h : c < m) :
    (twiceB (Int.ofNat (residueIndex m c k)) - twiceA (Int.ofNat (residueIndex m c k)))/2 = Int.ofNat (residueIndex m c k) ∧
    residueIndex m c k % m = c ∧ residueIndex m c k / m = k :=
  ⟨theta_pair_recovery _, residueIndex_mod m c k h, residueIndex_recovery m c k h⟩

theorem theta_dissection_exhaustive (m n : Nat) (h : 0 < m) : residueIndex m (n%m) (n/m) = n := by
  unfold residueIndex
  have he := Nat.mod_add_div n m
  omega
#print axioms theta_residue_fold
#print axioms theta_dissection_exhaustive
-- Bilateral theta dissection, including negative indices.
theorem theta_bilateral_reconstruct (m n : Int) : m*(n/m)+n%m=n := by
  have h := Int.emod_add_mul_ediv n m
  omega

theorem theta_bilateral_fold (m c k : Int) (hm : 0 < m) (hc : 0 <= c) (hl : c < m) :
    (twiceB (m*k+c)-twiceA (m*k+c))/2 = m*k+c ∧ (m*k+c)%m=c ∧ (m*k+c)/m=k := by
  constructor
  · exact theta_pair_recovery _
  · constructor
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hc hl]
    · rw [Int.mul_add_ediv_left k c (by omega : m ≠ 0), Int.ediv_eq_zero_of_lt hc hl, Int.add_zero]

-- Full exponent transformation under n = m*k+c.
theorem theta_dissection_A (m c k : Int) : twiceA (m*k+c) = m*m*k*k + m*k*(c+c-1) + twiceA c := by
  simp [twiceA, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem theta_dissection_B (m c k : Int) : twiceB (m*k+c) = m*m*k*k + m*k*(c+c+1) + twiceB c := by
  simp [twiceB, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega
-- Successive bilateral dissections preserve the original theta index.
theorem theta_nested_index (m l k i j : Int) : m*(l*k+i)+j = (m*l)*k+(m*i+j) := by
  simp [Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem theta_nested_recovery (m l k i j : Int) (hm : 0 < m) (hl : 0 < l) (hi : 0 <= i) (hil : i < l) (hj : 0 <= j) (hjm : j < m) :
    (m*(l*k+i)+j)%m=j ∧ ((m*(l*k+i)+j)/m)%l=i ∧ ((m*(l*k+i)+j)/m)/l=k := by
  have h1 := theta_bilateral_fold m j (l*k+i) hm hj hjm
  have h2 := theta_bilateral_fold l i k hl hi hil
  rw [h1.2.2]
  exact ⟨h1.2.1,h2.2.1,h2.2.2⟩
#print axioms theta_bilateral_fold
#print axioms theta_dissection_A
#print axioms theta_dissection_B
#print axioms theta_nested_recovery
-- Theta addition: index transformation and its exact inverse on the parity sublattice.
theorem theta_addition_norm (u v : Int) : (u+v)*(u+v)+(u-v)*(u-v)=2*(u*u+v*v) := by
  simp [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.two_mul]
  omega

theorem theta_addition_inverse (u v : Int) : ((u+v+(u-v))/2,(u+v-(u-v))/2)=(u,v) := by
  congr 1 <;> omega

theorem theta_addition_parity (u v : Int) : (u+v)%2=(u-v)%2 := by omega

theorem theta_addition_exact (s d : Int) (h : s%2=d%2) : (s+d)/2+(s-d)/2=s ∧ (s+d)/2-(s-d)/2=d := by omega
#print axioms theta_addition_norm
#print axioms theta_addition_exact
-- Exact subset transport of the theta addition map.
theorem theta_addition_injective (a b : Int × Int) (h : (a.1+a.2,a.1-a.2) = (b.1+b.2,b.1-b.2)) : a=b := by
  have hs := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  apply Prod.ext <;> omega

theorem theta_addition_kernel (s : (Int × Int) -> Prop) (a : Int × Int) : Growth.image (fun p : Int × Int => (p.1+p.2,p.1-p.2)) s (a.1+a.2,a.1-a.2) ↔ s a :=
  Growth.recover _ theta_addition_injective s a

-- Triangular theta product: shifted sum and difference.
theorem psi_addition_norm (u v : Int) : (u+v+1)*(u+v+1)+(u-v)*(u-v)=2*(twiceB u+twiceB v)+1 := by
  simp [twiceB, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.two_mul]
  omega

theorem psi_addition_parity (u v : Int) : (u+v+1)%2 ≠ (u-v)%2 := by omega
#print axioms theta_addition_kernel
#print axioms psi_addition_norm
-- Exact inverse of the shifted theta map on its admissible cone.
theorem psi_inverse (u v : Int) : ((u+v+1+(u-v)-1)/2,(u+v+1-(u-v)-1)/2)=(u,v) := by
  congr 1 <;> omega

theorem psi_cone (u v : Int) (hu : 0 <= u) (hv : 0 <= v) : -(u+v+1) < u-v ∧ u-v < u+v+1 := by omega

theorem psi_exact (s d : Int) (hp : s%2 ≠ d%2) (hl : -s < d) (hr : d < s) :
    let u := (s+d-1)/2
    let v := (s-d-1)/2
    0 <= u ∧ 0 <= v ∧ u+v+1=s ∧ u-v=d := by
  dsimp only
  omega
#print axioms psi_exact
-- Square-triangular product: two parity branches preserve the same weight.
theorem psi_square_branch_even (a b : Int) : (2*a+1)*(2*a+1)+(2*b)*(2*b)=4*(twiceB a+b*b)+1 := by
  simp [twiceB, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.two_mul]
  omega

theorem psi_square_branch_odd (a b : Int) : (2*b)*(2*b)+(2*a+1)*(2*a+1)=4*(twiceB a+b*b)+1 := by
  rw [Int.add_comm]
  exact psi_square_branch_even a b

theorem psi_branch_recover (a b : Int) : (2*a+1)/2=a ∧ (2*b)/2=b := by omega
#print axioms psi_square_branch_even
-- Branch selection for the square-triangular correspondence.
theorem psi_branch_inner (a b : Int) (ha : 0 <= a) (hb : -a <= b) (hc : b <= a) :
    -(2*a+1) < 2*b ∧ 2*b < 2*a+1 ∧ (2*a+1)%2 ≠ (2*b)%2 := by omega

theorem psi_branch_positive (a b : Int) (ha : 0 <= a) (hb : a < b) :
    -(2*b) < 2*a+1 ∧ 2*a+1 < 2*b ∧ (2*b)%2 ≠ (2*a+1)%2 := by omega

theorem psi_branch_negative (a b : Int) (ha : 0 <= a) (hb : b < -a) :
    -(-2*b) < -(2*a+1) ∧ -(2*a+1) < -2*b ∧ (-2*b)%2 ≠ (-(2*a+1))%2 := by omega

theorem psi_branch_exhaustive (a b : Int) : (-a <= b ∧ b <= a) ∨ a < b ∨ b < -a := by omega
#print axioms psi_branch_exhaustive
-- Recover the square-triangular indices from the selected cone coordinates.
def psiForward (a b : Int) : Int × Int := if b > a then (2*b,2*a+1) else if b < -a then (-2*b,-(2*a+1)) else (2*a+1,2*b)
def psiBackward (s d : Int) : Int × Int := if s%2=1 then ((s-1)/2,d/2) else if d>0 then ((d-1)/2,s/2) else ((-d-1)/2,-s/2)
theorem psi_branch_roundtrip (a b : Int) (ha : 0 <= a) : psiBackward (psiForward a b).1 (psiForward a b).2 = (a,b) := by
  by_cases hp : b > a
  · have he : (2*b)%2 ≠ 1 := by omega
    have hd : 0 < 2*a+1 := by omega
    simp only [psiForward, psiBackward, if_pos hp, Prod.fst, Prod.snd, if_neg he, if_pos hd]
    apply Prod.ext <;> omega
  · by_cases hn : b < -a
    · have he : (-2*b)%2 ≠ 1 := by omega
      have hd : ¬ 0 < -(2*a+1) := by omega
      simp only [psiForward, psiBackward, if_neg hp, if_pos hn, Prod.fst, Prod.snd, if_neg he, if_neg hd]
      apply Prod.ext <;> omega
    · have he : (2*a+1)%2=1 := by omega
      simp only [psiForward, psiBackward, if_neg hp, if_neg hn, Prod.fst, Prod.snd, if_pos he]
      apply Prod.ext <;> omega
#print axioms psi_branch_roundtrip
theorem psi_reverse_roundtrip (s d : Int) (hp : s%2 ≠ d%2) (hl : -s < d) (hr : d < s) : psiForward (psiBackward s d).1 (psiBackward s d).2 = (s,d) := by
  by_cases hs : s%2=1
  · have h1 : ¬ d/2 > (s-1)/2 := by omega
    have h2 : ¬ d/2 < -((s-1)/2) := by omega
    simp only [psiBackward, if_pos hs, Prod.fst, Prod.snd, psiForward, if_neg h1, if_neg h2]
    apply Prod.ext <;> omega
  · by_cases hd : d>0
    · have h1 : s/2 > (d-1)/2 := by omega
      simp only [psiBackward, if_neg hs, if_pos hd, Prod.fst, Prod.snd, psiForward, if_pos h1]
      apply Prod.ext <;> omega
    · have h1 : ¬ -s/2 > (-d-1)/2 := by omega
      have h2 : -s/2 < -((-d-1)/2) := by omega
      simp only [psiBackward, if_neg hs, if_neg hd, Prod.fst, Prod.snd, psiForward, if_neg h1, if_pos h2]
      apply Prod.ext <;> omega
#print axioms psi_reverse_roundtrip
theorem psi_forward_weight (a b : Int) : (psiForward a b).1*(psiForward a b).1+(psiForward a b).2*(psiForward a b).2=4*(twiceB a+b*b)+1 := by
  by_cases hp : b>a
  · simpa [psiForward,hp] using psi_square_branch_odd a b
  · by_cases hn : b < -a
    · simp only [psiForward,if_neg hp,if_pos hn,Prod.fst,Prod.snd]
      have h := psi_square_branch_odd a b
      simp [Int.neg_mul, Int.mul_neg] at h ⊢
      simpa [Int.mul_assoc] using h
    · simpa [psiForward,hp,hn] using psi_square_branch_even a b
#print axioms psi_forward_weight
theorem psi_forward_admissible (a b : Int) (ha : 0 <= a) : let p := psiForward a b; -p.1 < p.2 ∧ p.2 < p.1 ∧ p.1%2 ≠ p.2%2 := by
  dsimp only
  by_cases hp : b>a
  · simpa [psiForward,hp] using psi_branch_positive a b ha hp
  · by_cases hn : b < -a
    · simpa [psiForward,hp,hn] using psi_branch_negative a b ha hn
    · simpa [psiForward,hp,hn] using psi_branch_inner a b ha (by omega) (by omega)
theorem psi_weight_correspondence (a b : Int) (ha : 0 <= a) :
    let p := psiForward a b
    let u := (p.1+p.2-1)/2
    let v := (p.1-p.2-1)/2
    0 <= u ∧ 0 <= v ∧ twiceB u+twiceB v=2*(twiceB a+b*b) := by
  dsimp only
  have h := psi_forward_admissible a b ha
  dsimp only at h
  have e := psi_exact _ _ h.2.2 h.1 h.2.1
  dsimp only at e
  have w := psi_addition_norm (((psiForward a b).1+(psiForward a b).2-1)/2) (((psiForward a b).1-(psiForward a b).2-1)/2)
  rw [e.2.2.1,e.2.2.2] at w
  have f := psi_forward_weight a b
  exact ⟨e.1,e.2.1,by omega⟩
#print axioms psi_weight_correspondence
-- Complete inverse composition for square-triangular indices.
theorem psi_composed_recovery (a b : Int) (ha : 0 <= a) :
    let p := psiForward a b
    let u := (p.1+p.2-1)/2
    let v := (p.1-p.2-1)/2
    psiBackward (u+v+1) (u-v) = (a,b) := by
  dsimp only
  have h := psi_forward_admissible a b ha
  dsimp only at h
  have e := psi_exact _ _ h.2.2 h.1 h.2.1
  dsimp only at e
  rw [e.2.2.1,e.2.2.2]
  exact psi_branch_roundtrip a b ha
#print axioms psi_composed_recovery
theorem psi_composed_reverse (u v : Int) (hu : 0 <= u) (hv : 0 <= v) :
    let p := psiBackward (u+v+1) (u-v)
    let q := psiForward p.1 p.2
    ((q.1+q.2-1)/2,(q.1-q.2-1)/2)=(u,v) := by
  dsimp only
  have h := psi_cone u v hu hv
  have e := psi_reverse_roundtrip (u+v+1) (u-v) (psi_addition_parity u v) h.1 h.2
  rw [e]
  exact psi_inverse u v
#print axioms psi_composed_reverse
theorem psi_backward_nonnegative (s d : Int) (hp : s%2 ≠ d%2) (hl : -s < d) (hr : d < s) : 0 <= (psiBackward s d).1 := by
  unfold psiBackward
  split
  · simp only [Prod.fst]; omega
  · split <;> simp only [Prod.fst] <;> omega

theorem psi_reverse_weight (u v : Int) (hu : 0 <= u) (hv : 0 <= v) :
    let p := psiBackward (u+v+1) (u-v)
    0 <= p.1 ∧ twiceB u+twiceB v=2*(twiceB p.1+p.2*p.2) := by
  dsimp only
  have h := psi_cone u v hu hv
  have hp := psi_addition_parity u v
  have e := psi_reverse_roundtrip (u+v+1) (u-v) hp h.1 h.2
  have w := psi_forward_weight (psiBackward (u+v+1) (u-v)).1 (psiBackward (u+v+1) (u-v)).2
  rw [e] at w
  simp only [Prod.fst,Prod.snd] at w
  have n := psi_addition_norm u v
  exact ⟨psi_backward_nonnegative _ _ hp h.1 h.2,by omega⟩
#print axioms psi_reverse_weight
-- Weight-fiber correspondence: exact membership and both inverses.
theorem psi_weight_fiber (a b w : Int) (ha : 0 <= a) :
    let p := psiForward a b
    let u := (p.1+p.2-1)/2
    let v := (p.1-p.2-1)/2
    (twiceB u+twiceB v=2*w) ↔ (twiceB a+b*b=w) := by
  dsimp only
  have h := psi_weight_correspondence a b ha
  dsimp only at h
  omega
#print axioms psi_weight_fiber
-- Package the verified coefficient-fiber correspondence without assuming a series library.
theorem psi_fiber_exists (w : Int) : (Exists fun a : Int => Exists fun b : Int => 0 <= a ∧ twiceB a+b*b=w) ↔ (Exists fun u : Int => Exists fun v : Int => 0 <= u ∧ 0 <= v ∧ twiceB u+twiceB v=2*w) := by
  constructor
  · rintro ⟨a,b,ha,hw⟩
    have h := psi_weight_correspondence a b ha
    dsimp only at h
    exact ⟨((psiForward a b).1+(psiForward a b).2-1)/2,((psiForward a b).1-(psiForward a b).2-1)/2,h.1,h.2.1,by omega⟩
  · rintro ⟨u,v,hu,hv,hw⟩
    have h := psi_reverse_weight u v hu hv
    dsimp only at h
    exact ⟨(psiBackward (u+v+1) (u-v)).1,(psiBackward (u+v+1) (u-v)).2,h.1,by omega⟩
#print axioms psi_fiber_exists
-- Package the actual coefficient fibers as mutually inverse functions.
def psiLeftFiber (w : Int) := {p : Int × Int // 0 <= p.1 ∧ twiceB p.1+p.2*p.2=w}
def psiRightFiber (w : Int) := {p : Int × Int // 0 <= p.1 ∧ 0 <= p.2 ∧ twiceB p.1+twiceB p.2=2*w}
def psiFiberTo (w : Int) (p : psiLeftFiber w) : psiRightFiber w := by
  have h := psi_weight_correspondence p.val.1 p.val.2 p.property.1
  dsimp only at h
  exact ⟨(((psiForward p.val.1 p.val.2).1+(psiForward p.val.1 p.val.2).2-1)/2,((psiForward p.val.1 p.val.2).1-(psiForward p.val.1 p.val.2).2-1)/2),h.1,h.2.1,by exact h.2.2.trans (congrArg (fun x : Int => 2*x) p.property.2)⟩
def psiFiberFrom (w : Int) (p : psiRightFiber w) : psiLeftFiber w := by
  have h := psi_reverse_weight p.val.1 p.val.2 p.property.1 p.property.2.1
  dsimp only at h
  exact ⟨psiBackward (p.val.1+p.val.2+1) (p.val.1-p.val.2),h.1,by have e := p.property.2.2; have he := h.2; omega⟩
theorem psiFiberLeftInverse (w : Int) (p : psiLeftFiber w) : psiFiberFrom w (psiFiberTo w p)=p := by
  apply Subtype.ext
  exact psi_composed_recovery p.val.1 p.val.2 p.property.1
theorem psiFiberRightInverse (w : Int) (p : psiRightFiber w) : psiFiberTo w (psiFiberFrom w p)=p := by
  apply Subtype.ext
  exact psi_composed_reverse p.val.1 p.val.2 p.property.1 p.property.2.1
#print axioms psiFiberLeftInverse
#print axioms psiFiberRightInverse
-- Exact subset recovery inside each coefficient fiber.
theorem psiFiberInjective (w : Int) (a b : psiLeftFiber w) (h : psiFiberTo w a = psiFiberTo w b) : a=b := by
  have e := congrArg (psiFiberFrom w) h
  simpa only [psiFiberLeftInverse] using e
theorem psiFiberKernel (w : Int) (s : psiLeftFiber w -> Prop) (a : psiLeftFiber w) : Growth.image (psiFiberTo w) s (psiFiberTo w a) ↔ s a :=
  Growth.recover _ (psiFiberInjective w) s a
#print axioms psiFiberKernel
-- Cubic theta: the quadratic weight expressed through the locked difference.
theorem cubic_theta_affine (a b : Int) : a*a+a*b+b*b=3*a*b+(b-a)*(b-a) := by
  rw [Int.mul_assoc 3 a b]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega
-- Divisibility by three is precisely the zero difference residue.
theorem cubic_theta_residue (a b : Int) : (a*a+a*b+b*b)%3=((b-a)*(b-a))%3 := by
  rw [cubic_theta_affine]
  have h : 3*a*b=3*(a*b) := by simp [Int.mul_assoc]
  rw [h]
  omega
#print axioms cubic_theta_affine
#print axioms cubic_theta_residue
theorem cubic_zero_residue (a b : Int) : (a*a+a*b+b*b)%3=0 ↔ (b-a)%3=0 := by
  rw [cubic_theta_residue]
  rw [Int.mul_emod]
  have h : 0 <= (b-a)%3 ∧ (b-a)%3 < 3 := by omega
  have e : (b-a)%3=0 ∨ (b-a)%3=1 ∨ (b-a)%3=2 := by omega
  rcases e with e|e|e <;> simp [e]
theorem cubic_inverse_coordinates (x y : Int) : ((2*(x-y)+(x+2*y))/3,((x+2*y)-(x-y))/3)=(x,y) := by
  apply Prod.ext <;> omega
theorem cubic_fold_weight (x y : Int) : (x-y)*(x-y)+(x-y)*(x+2*y)+(x+2*y)*(x+2*y)=3*(x*x+x*y+y*y) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm y x, Int.mul_comm x 2, Int.mul_comm y 2, Int.mul_comm x (2*y), Int.mul_comm y (2*y)]
  omega
#print axioms cubic_zero_residue
#print axioms cubic_inverse_coordinates
#print axioms cubic_fold_weight
theorem cubic_reverse_coordinates (a b : Int) (h : (b-a)%3=0) : ((2*a+b)/3-(b-a)/3,(2*a+b)/3+2*((b-a)/3))=(a,b) := by
  apply Prod.ext <;> omega
theorem cubic_fold_injective (a b : Int × Int) (h : (a.1-a.2,a.1+2*a.2)=(b.1-b.2,b.1+2*b.2)) : a=b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change a.1-a.2=b.1-b.2 at h1
  change a.1+2*a.2=b.1+2*b.2 at h2
  apply Prod.ext <;> omega
theorem cubic_fold_kernel (s : (Int × Int) -> Prop) (a : Int × Int) : Growth.image (fun p : Int × Int => (p.1-p.2,p.1+2*p.2)) s (a.1-a.2,a.1+2*a.2) ↔ s a :=
  Growth.recover _ cubic_fold_injective s a
#print axioms cubic_reverse_coordinates
#print axioms cubic_fold_kernel
-- Combined cubic reduction: retain the original pair and recover its weight.
theorem cubic_reduction_cycle (a b : Int) (h : (b-a)%3=0) :
    let x := (2*a+b)/3
    let y := (b-a)/3
    (x-y,x+2*y)=(a,b) ∧ a*a+a*b+b*b=3*(x*x+x*y+y*y) := by
  dsimp only
  have e := cubic_reverse_coordinates a b h
  have w := cubic_fold_weight ((2*a+b)/3) ((b-a)/3)
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst,Prod.snd] at e1 e2
  rw [e1,e2] at w
  exact ⟨e,w⟩
#print axioms cubic_reduction_cycle
-- Repeated cubic expansion retains weight and recovers each predecessor.
def cubicExpand (p : Int × Int) : Int × Int := (p.1-p.2,p.1+2*p.2)
def cubicWeight (p : Int × Int) : Int := p.1*p.1+p.1*p.2+p.2*p.2
def cubicIterate : Nat -> (Int × Int) -> (Int × Int)
  | 0, p => p
  | n+1, p => cubicExpand (cubicIterate n p)
theorem cubic_iterate_weight (n : Nat) (p : Int × Int) : cubicWeight (cubicIterate n p)=3^n*cubicWeight p := by
  induction n with
  | zero => simp [cubicIterate]
  | succ n ih =>
    change cubicWeight (cubicExpand (cubicIterate n p)) = _
    rw [show cubicWeight (cubicExpand (cubicIterate n p))=3*cubicWeight (cubicIterate n p) from cubic_fold_weight _ _,ih,Int.pow_succ]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
theorem cubic_iterate_injective (n : Nat) (a b : Int × Int) (h : cubicIterate n a=cubicIterate n b) : a=b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (cubic_fold_injective _ _ h)
#print axioms cubic_iterate_weight
#print axioms cubic_iterate_injective
def cubicReduce (p : Int × Int) : Int × Int := ((2*p.1+p.2)/3,(p.2-p.1)/3)
def cubicRecover : Nat -> (Int × Int) -> (Int × Int)
  | 0, p => p
  | n+1, p => cubicRecover n (cubicReduce p)
theorem cubic_recover_iterate (n : Nat) (p : Int × Int) : cubicRecover n (cubicIterate n p)=p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cubicRecover n (cubicReduce (cubicExpand (cubicIterate n p)))=p
    rw [show cubicReduce (cubicExpand (cubicIterate n p))=cubicIterate n p from cubic_inverse_coordinates _ _]
    exact ih
theorem cubic_iterate_kernel (n : Nat) (s : (Int × Int) -> Prop) (p : Int × Int) : Growth.image (cubicIterate n) s (cubicIterate n p) ↔ s p := Growth.recover _ (cubic_iterate_injective n) s p
#print axioms cubic_recover_iterate
#print axioms cubic_iterate_kernel
-- Exact image of repeated cubic expansion, characterized by weight divisibility.
theorem cubic_iterate_exact (n : Nat) (p : Int × Int) : (Exists fun q => cubicIterate n q=p) ↔ cubicWeight p % (3^n : Int)=0 := by
  induction n generalizing p with
  | zero => simp [cubicIterate]
  | succ n ih =>
    constructor
    · rintro ⟨q,rfl⟩
      rw [cubic_iterate_weight, Int.mul_emod]
      simp
    · intro h
      rw [Int.pow_succ] at h
      have hz : cubicWeight p % 3=0 := by
        have e := Int.emod_add_mul_ediv (cubicWeight p) ((3:Int)^n*3)
        rw [h] at e
        have he : (3:Int)^n*3*(cubicWeight p / ((3:Int)^n*3))=3*((3:Int)^n*(cubicWeight p / ((3:Int)^n*3))) := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        rw [he] at e
        omega
      have hr := (cubic_zero_residue p.1 p.2).mp hz
      have e := cubic_reduction_cycle p.1 p.2 hr
      have hw : cubicWeight p=3*cubicWeight (cubicReduce p) := e.2
      have hp : cubicExpand (cubicReduce p)=p := by exact e.1.trans (Prod.eta p)
      have hd : cubicWeight (cubicReduce p) % (3:Int)^n=0 := by
        have he := Int.emod_add_mul_ediv (cubicWeight p) ((3:Int)^n*3)
        rw [h] at he
        have hh : (3:Int)^n*3*(cubicWeight p / ((3:Int)^n*3))=3*((3:Int)^n*(cubicWeight p / ((3:Int)^n*3))) := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        rw [hh] at he
        have he2 := hw
        have hx : cubicWeight (cubicReduce p)=(3:Int)^n*(cubicWeight p / ((3:Int)^n*3)) := by omega
        rw [hx,Int.mul_emod]; simp
      obtain ⟨q,hq⟩ := (ih (cubicReduce p)).mpr hd
      exact ⟨q,by change cubicExpand (cubicIterate n q)=p; rw [hq]; exact hp⟩
#print axioms cubic_iterate_exact
-- Recover the unique original pair directly from the residue-qualified image.
theorem cubic_residue_recovery (n : Nat) (p : Int × Int) (h : cubicWeight p % (3^n : Int)=0) : cubicIterate n (cubicRecover n p)=p := by
  obtain ⟨q,hq⟩ := (cubic_iterate_exact n p).mpr h
  rw [← hq, cubic_recover_iterate]
theorem cubic_residue_weight_recovery (n : Nat) (p : Int × Int) (h : cubicWeight p % (3^n : Int)=0) : cubicWeight p=3^n*cubicWeight (cubicRecover n p) := by
  have e := cubic_iterate_weight n (cubicRecover n p)
  rw [cubic_residue_recovery n p h] at e
  exact e
#print axioms cubic_residue_recovery
#print axioms cubic_residue_weight_recovery
-- Shared square reduction, contrasted with the retained cubic reduction.
theorem square_reduction_weight (x y : Int) : (x-y)*(x-y)+(x+y)*(x+y)=2*(x*x+y*y) := by
  simpa [Int.add_comm] using theta_addition_norm x y
theorem square_reduction_recover (x y : Int) : ((x-y+(x+y))/2,((x+y)-(x-y))/2)=(x,y) := by
  apply Prod.ext <;> omega
theorem square_reduction_exact (a b : Int) (h : a%2=b%2) : ((a+b)/2-(b-a)/2,(a+b)/2+(b-a)/2)=(a,b) := by
  apply Prod.ext <;> omega
#print axioms square_reduction_weight
#print axioms square_reduction_exact
-- Common affine displacement of the square and cubic expansions.
theorem square_cubic_displacement (a b : Int) : (a+b)-(a-b)=2*b ∧ (a+2*b)-(a-b)=3*b := by omega
-- Square residue qualification, expressed through the quadratic weight.
theorem square_zero_residue (a b : Int) : (a*a+b*b)%2=0 ↔ (b-a)%2=0 := by
  rw [Int.add_emod, Int.mul_emod a a 2, Int.mul_emod b b 2]
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb] <;> omega
#print axioms square_cubic_displacement
#print axioms square_zero_residue
-- General paired transformation: displacement and exact inverse.
theorem paired_displacement (m a b : Int) : (a+(m-1)*b)-(a-b)=m*b := by
  rw [Int.sub_mul]
  simp only [Int.one_mul]
  omega
-- The square and cubic weights are instances of one quadratic scaling law.
theorem paired_weight (m a b : Int) :
    (a-b)*(a-b)+(m-2)*(a-b)*(a+(m-1)*b)+(a+(m-1)*b)*(a+(m-1)*b) = m*(a*a+(m-2)*a*b+b*b) := by
  grind
#print axioms paired_displacement
#print axioms paired_weight
def pairedExpand (m : Int) (p : Int × Int) : Int × Int := (p.1-p.2,p.1+(m-1)*p.2)
def pairedReduce (m : Int) (p : Int × Int) : Int × Int := (p.1+(p.2-p.1)/m,(p.2-p.1)/m)
theorem paired_recover (m : Int) (hm : m ≠ 0) (p : Int × Int) : pairedReduce m (pairedExpand m p)=p := by
  unfold pairedReduce pairedExpand
  simp only
  rw [paired_displacement]
  rw [Int.mul_comm m p.2, Int.mul_ediv_cancel _ hm]
  apply Prod.ext <;> omega
#print axioms paired_recover
theorem paired_injective (m : Int) (hm : m ≠ 0) (a b : Int × Int) (h : pairedExpand m a=pairedExpand m b) : a=b := by
  have e := congrArg (pairedReduce m) h
  simpa only [paired_recover m hm] using e
theorem paired_exact (m : Int) (hm : m ≠ 0) (p : Int × Int) : (Exists fun q => pairedExpand m q=p) ↔ (p.2-p.1)%m=0 := by
  constructor
  · rintro ⟨q,rfl⟩
    change ((q.1+(m-1)*q.2)-(q.1-q.2))%m=0
    rw [paired_displacement,Int.mul_emod]
    simp
  · intro h
    refine ⟨pairedReduce m p,?_⟩
    have e := Int.emod_add_mul_ediv (p.2-p.1) m
    rw [h] at e
    unfold pairedExpand pairedReduce
    apply Prod.ext
    · simp
    · simp only
      rw [Int.sub_mul,Int.one_mul]
      omega
#print axioms paired_injective
#print axioms paired_exact
theorem paired_kernel (m : Int) (hm : m ≠ 0) (s : (Int × Int) -> Prop) (p : Int × Int) : Growth.image (pairedExpand m) s (pairedExpand m p) ↔ s p := Growth.recover _ (paired_injective m hm) s p
theorem paired_reverse (m : Int) (hm : m ≠ 0) (p : Int × Int) (h : (p.2-p.1)%m=0) : pairedExpand m (pairedReduce m p)=p := by
  obtain ⟨q,hq⟩ := (paired_exact m hm p).mpr h
  rw [← hq,paired_recover m hm]
-- Next formula carrier: fifth-power difference in the Rogers–Ramanujan relation.
theorem rr_fifth_difference (u v : Int) (h : u*v=1) : u^5-v^5=(u-v)^5+5*(u-v)^3+5*(u-v) := by
  grind
#print axioms paired_kernel
#print axioms paired_reverse
#print axioms rr_fifth_difference
theorem fifth_difference_general (a b : Int) : b^5-a^5=(b-a)^5+5*(a*b)*(b-a)^3+5*(a*b)^2*(b-a) := by
  grind
theorem third_difference_general (a b : Int) : b^3-a^3=(b-a)^3+3*(a*b)*(b-a) := by
  grind
#print axioms fifth_difference_general
#print axioms third_difference_general
-- Odd power differences share a second-order recurrence.
theorem odd_power_difference_step (a b : Int) (n : Nat) : b^(n+4)-a^(n+4)=((b-a)^2+2*a*b)*(b^(n+2)-a^(n+2))-(a*b)^2*(b^n-a^n) := by
  simp only [Int.pow_succ]
  grind
theorem odd_power_difference_base (a b : Int) : b^1-a^1=b-a := by grind
#print axioms odd_power_difference_step
#print axioms odd_power_difference_base
-- Next formula carrier: Ramanujan prime-power recurrence and its determinant.
theorem recurrence_quadratic_scale (a b x y : Int) : (a*x-b*y)^2-a*(a*x-b*y)*x+b*x^2=b*(x^2-a*x*y+b*y^2) := by grind
theorem recurrence_pair_recover (a b x y : Int) (h : b ≠ 0) : (a*x-(a*x-b*y))/b=y := by
  have e : a*x-(a*x-b*y)=y*b := by grind
  rw [e,Int.mul_ediv_cancel _ h]
theorem recurrence_pair_exact (a b u v : Int) (h : (a*v-u)%b=0) : a*v-b*((a*v-u)/b)=u := by
  have e := Int.emod_add_mul_ediv (a*v-u) b
  rw [h] at e
  omega
#print axioms recurrence_quadratic_scale
#print axioms recurrence_pair_recover
#print axioms recurrence_pair_exact
-- Retain the recurrence determinant across consecutive steps.
def tauCarrier (a b : Int) : Nat -> Int
  | 0 => 1
  | 1 => a
  | n+2 => a*tauCarrier a b (n+1)-b*tauCarrier a b n
theorem tau_carrier_cassini (a b : Int) (n : Nat) : tauCarrier a b (n+1)^2-tauCarrier a b (n+2)*tauCarrier a b n=b^(n+1) := by
  induction n with
  | zero => simp only [tauCarrier, Int.pow_succ]; grind
  | succ n ih =>
    have h1 : tauCarrier a b (n+2)=a*tauCarrier a b (n+1)-b*tauCarrier a b n := rfl
    have h2 : tauCarrier a b (n+3)=a*tauCarrier a b (n+2)-b*tauCarrier a b (n+1) := rfl
    rw [Int.pow_succ]
    calc
      _ = b*(tauCarrier a b (n+1)^2-tauCarrier a b (n+2)*tauCarrier a b n) := by grind
      _ = _ := by rw [ih]; grind
#print axioms tau_carrier_cassini
-- Next carrier: the 691 congruence obtained from the weight-12 coefficient relation.
theorem tau691_from_coefficients (s t c : Int) (h : 65520*(s-t)=691*c) : (s-t)%691=0 := by
  omega
theorem tau691_exact_recovery (s t : Int) (h : (s-t)%691=0) : t+691*((s-t)/691)=s := by omega
-- Complementary divisor coordinates retain both product and displacement.
theorem divisor_pair_norm (a b : Int) : (a+b)^2-(b-a)^2=4*(a*b) := by grind
theorem divisor_pair_inverse (a b : Int) : ((a+b-(b-a))/2,(a+b+(b-a))/2)=(a,b) := by apply Prod.ext <;> omega
#print axioms tau691_from_coefficients
#print axioms tau691_exact_recovery
#print axioms divisor_pair_norm
#print axioms divisor_pair_inverse
-- Divisor pair exact image and product recovery.
theorem divisor_pair_exact (s r : Int) : (Exists fun p : Int × Int => (p.1+p.2,p.2-p.1)=(s,r)) ↔ s%2=r%2 := by
  constructor
  · rintro ⟨p,h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    omega
  · intro h
    refine ⟨((s-r)/2,(s+r)/2),?_⟩
    apply Prod.ext <;> omega
theorem divisor_pair_product (s r n : Int) (h : s%2=r%2) (hn : s^2-r^2=4*n) : ((s-r)/2)*((s+r)/2)=n := by
  have ha : 2*((s-r)/2)=s-r := by omega
  have hb : 2*((s+r)/2)=s+r := by omega
  grind
#print axioms divisor_pair_exact
#print axioms divisor_pair_product
-- Next carrier: Ramanujan differential equations, algebraic discriminant derivative.
theorem discriminant_derivative_carrier (p q r dq dr : Int) (hq : 3*dq=p*q-r) (hr : 2*dr=p*r-q*q) : 3*q*q*dq-2*r*dr=p*(q^3-r^2) := by grind
theorem discriminant_displacement_recovery (q r d : Int) (h : q^3-r^2=1728*d) : (q^3-r^2)/1728=d := by omega
theorem discriminant_derivative_recovery (p q r dq dr d : Int) (hq : 3*dq=p*q-r) (hr : 2*dr=p*r-q*q) (h : q^3-r^2=1728*d) : 3*q*q*dq-2*r*dr=1728*p*d := by
  rw [discriminant_derivative_carrier p q r dq dr hq hr,h]
  grind
#print axioms discriminant_derivative_carrier
#print axioms discriminant_displacement_recovery
#print axioms discriminant_derivative_recovery
-- Differential elimination: recover Q and R from P and its derivatives.
theorem differential_eliminate_q (p q dp : Int) (h : 12*dp=p*p-q) : q=p*p-12*dp := by omega
theorem differential_eliminate_r (p q r dp dq ddp : Int) (h1 : 12*dp=p*p-q) (h2 : 3*dq=p*q-r) (h3 : dq=2*p*dp-12*ddp) : r=p^3-18*p*dp+36*ddp := by grind
theorem differential_chazy_carrier (p q r dp dq dr ddp dddp : Int) (h1 : 12*dp=p*p-q) (h2 : 3*dq=p*q-r) (h3 : 2*dr=p*r-q*q) (h4 : dq=2*p*dp-12*ddp) (h5 : dr=3*p*p*dp-18*dp*dp-18*p*ddp+36*dddp) : 2*dddp=2*p*ddp-3*dp*dp := by
  have hq := differential_eliminate_q p q dp h1
  have hr := differential_eliminate_r p q r dp dq ddp h1 h2 h4
  subst q
  subst r
  grind
#print axioms differential_eliminate_q
#print axioms differential_eliminate_r
#print axioms differential_chazy_carrier
-- Reverse differential elimination under the retained derivative relations.
theorem differential_reverse_carrier (p dp ddp dddp q r dq dr : Int) (hq : q=p*p-12*dp) (hr : r=p^3-18*p*dp+36*ddp) (hdq : dq=2*p*dp-12*ddp) (hdr : dr=3*p*p*dp-18*dp*dp-18*p*ddp+36*dddp) (hc : 2*dddp=2*p*ddp-3*dp*dp) : 12*dp=p*p-q ∧ 3*dq=p*q-r ∧ 2*dr=p*r-q*q := by
  subst q
  subst r
  subst dq
  subst dr
  constructor
  · omega
  · constructor <;> grind
#print axioms differential_reverse_carrier
-- Next carrier: the degenerate discriminant branch Q=s², R=s³.
theorem discriminant_zero_branch (s : Int) : (s^2)^3-(s^3)^2=0 := by grind
theorem discriminant_branch_motion (p s dp ds : Int) (hp : 12*dp=p*p-s*s) (hs : 6*ds=s*(p-s)) : 12*(dp-ds)=(p-s)^2 := by grind
theorem discriminant_branch_reconstruct (p s dp ds : Int) (hh : 12*(dp-ds)=(p-s)^2) (hs : 6*ds=s*(p-s)) : 12*dp=p*p-s*s := by grind
#print axioms discriminant_zero_branch
#print axioms discriminant_branch_motion
#print axioms discriminant_branch_reconstruct
theorem bilateral_term_carrier (a b q x y : Int) (h : (1-b*q)*y=(1-a*q)*x) : y-x=q*(b*y-a*x) := by grind
theorem bilateral_term_reverse (a b q x y : Int) (h : y-x=q*(b*y-a*x)) : (1-b*q)*y=(1-a*q)*x := by grind
theorem bilateral_term_unique (a b q x y z : Int) (hn : 1-b*q ≠ 0) (hy : (1-b*q)*y=(1-a*q)*x) (hz : (1-b*q)*z=(1-a*q)*x) : y=z := by
  have e : (1-b*q)*(y-z)=0 := by grind
  rcases Int.mul_eq_zero.mp e with h|h
  · exact False.elim (hn h)
  · omega
#print axioms bilateral_term_carrier
#print axioms bilateral_term_reverse
#print axioms bilateral_term_unique
-- Compose adjacent bilateral term relations without division.
theorem bilateral_two_step (a b q t z x y w : Int) (h1 : (1-b*q)*y=z*(1-a*q)*x) (h2 : (1-b*q*t)*w=z*(1-a*q*t)*y) : (1-b*q)*(1-b*q*t)*w=z*z*(1-a*q)*(1-a*q*t)*x := by
  calc
    _ = (1-b*q)*((1-b*q*t)*w) := by grind
    _ = (1-b*q)*(z*(1-a*q*t)*y) := by rw [h2]
    _ = z*(1-a*q*t)*((1-b*q)*y) := by grind
    _ = _ := by rw [h1]; grind
theorem bilateral_predecessor_unique (a b q z x y w : Int) (hn : z*(1-a*q) ≠ 0) (h1 : (1-b*q)*y=z*(1-a*q)*x) (h2 : (1-b*q)*y=z*(1-a*q)*w) : x=w := by
  have e : (z*(1-a*q))*(x-w)=0 := by grind
  rcases Int.mul_eq_zero.mp e with h|h
  · exact False.elim (hn h)
  · omega
#print axioms bilateral_two_step
#print axioms bilateral_predecessor_unique
-- Finite product decomposition underlying q-Pochhammer shifts.
def intakePoch (a q : Int) : Nat -> Int
  | 0 => 1
  | n+1 => intakePoch a q n * (1-a*q^n)
theorem intake_poch_split (a q : Int) (m n : Nat) : intakePoch a q (m+n)=intakePoch a q m * intakePoch (a*q^m) q n := by
  induction n with
  | zero => simp [intakePoch]
  | succ n ih =>
    change intakePoch a q (m+n)*(1-a*q^(m+n))=intakePoch a q m*(intakePoch (a*q^m) q n*(1-(a*q^m)*q^n))
    rw [ih,Int.pow_add]
    grind
#print axioms intake_poch_split
-- Next formula carrier: Ramanujan's 1103 + 26390*n series weight.
theorem pi_weight_exact (w : Int) : (Exists fun n : Int => 1103+26390*n=w) ↔ (w-1103)%26390=0 := by
  constructor
  · rintro ⟨n,hn⟩; omega
  · intro h; exact ⟨(w-1103)/26390, by omega⟩
theorem pi_weight_recover (n : Int) : (1103+26390*n-1103)/26390=n := by omega
theorem pi_weight_step_general (n k : Int) : (1103+26390*(n+k))-(1103+26390*n)=26390*k := by omega
#print axioms pi_weight_exact
#print axioms pi_weight_recover
#print axioms pi_weight_step_general
def intakeFactorial : Nat -> Nat
  | 0 => 1
  | n+1 => (n+1)*intakeFactorial n
theorem pi_factorial_step (n : Nat) : intakeFactorial (4*(n+1))=(4*n+4)*(4*n+3)*(4*n+2)*(4*n+1)*intakeFactorial (4*n) := by
  have h : 4*(n+1)=4*n+1+1+1+1 := by omega
  rw [h]
  simp only [intakeFactorial]
  grind
theorem pi_weight_nonnegative_exact (w : Int) : (Exists fun n : Int => 0 ≤ n ∧ 1103+26390*n=w) ↔ 1103 ≤ w ∧ (w-1103)%26390=0 := by
  constructor
  · rintro ⟨n,hn,hw⟩; omega
  · intro h; exact ⟨(w-1103)/26390,by omega,by omega⟩
#print axioms pi_factorial_step
#print axioms pi_weight_nonnegative_exact
def piNumerator (n : Nat) : Nat := intakeFactorial (4*n)*(1103+26390*n)
def piDenominator (n : Nat) : Nat := (intakeFactorial n)^4*396^(4*n)
theorem pi_numerator_step (n : Nat) : piNumerator (n+1)*(1103+26390*n)=piNumerator n*((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))*(1103+26390*(n+1)) := by
  unfold piNumerator
  rw [pi_factorial_step]
  grind
theorem pi_denominator_step (n : Nat) : piDenominator (n+1)=piDenominator n*(n+1)^4*396^4 := by
  unfold piDenominator
  rw [show 4*(n+1)=4*n+4 by omega,Nat.pow_add]
  simp only [intakeFactorial, Nat.mul_pow]
  grind
#print axioms pi_numerator_step
#print axioms pi_denominator_step
theorem pi_coefficient_cross (n : Nat) : piNumerator (n+1)*piDenominator n*(1103+26390*n)*((n+1)^4*396^4)=piNumerator n*piDenominator (n+1)*((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))*(1103+26390*(n+1)) := by
  calc
    _ = (piNumerator (n+1)*(1103+26390*n))*(piDenominator n*(n+1)^4*396^4) := by grind
    _ = _ := by rw [pi_numerator_step, ← pi_denominator_step]; grind
theorem intake_factorial_positive (n : Nat) : 0 < intakeFactorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
theorem pi_denominator_positive (n : Nat) : 0 < piDenominator n := by
  unfold piDenominator
  exact Nat.mul_pos (Nat.pow_pos (intake_factorial_positive n)) (Nat.pow_pos (by decide))
#print axioms pi_coefficient_cross
#print axioms pi_denominator_positive
-- Hypergeometric reduction of the factorial transition.
theorem pi_factor_reduction (n : Nat) : (4*n+4)*(4*n+3)*(4*n+2)*(4*n+1)=8*(n+1)*(4*n+3)*(2*n+1)*(4*n+1) := by grind
theorem pi_scale_reduction : (396:Nat)^4=256*99^4 := by decide
theorem pi_hypergeometric_cross (n : Nat) : piNumerator (n+1)*piDenominator n*(1103+26390*n)*(32*(n+1)^3*99^4)=piNumerator n*piDenominator (n+1)*(4*n+3)*(2*n+1)*(4*n+1)*(1103+26390*(n+1)) := by
  have h := pi_coefficient_cross n
  rw [pi_factor_reduction, pi_scale_reduction] at h
  have e : (8*(n+1))*(piNumerator (n+1)*piDenominator n*(1103+26390*n)*(32*(n+1)^3*99^4))=(8*(n+1))*(piNumerator n*piDenominator (n+1)*(4*n+3)*(2*n+1)*(4*n+1)*(1103+26390*(n+1))) := by grind
  exact Nat.eq_of_mul_eq_mul_left (by omega) e
#print axioms pi_hypergeometric_cross
-- Next formula: hypergeometric coefficient recurrence for parameters 1/4,1/2,3/4.
theorem hyper_operator_carrier (n x y : Int) (h : 32*(n+1)^3*y=(4*n+1)*(2*n+1)*(4*n+3)*x) : 32*(n+1)^3*(y-x)=((4*n+1)*(2*n+1)*(4*n+3)-32*(n+1)^3)*x := by grind
theorem hyper_operator_reverse (n x y : Int) (h : 32*(n+1)^3*(y-x)=((4*n+1)*(2*n+1)*(4*n+3)-32*(n+1)^3)*x) : 32*(n+1)^3*y=(4*n+1)*(2*n+1)*(4*n+3)*x := by grind
#print axioms hyper_operator_carrier
#print axioms hyper_operator_reverse
theorem hyper_displacement_expanded (n x y : Int) (h : 32*(n+1)^3*y=(4*n+1)*(2*n+1)*(4*n+3)*x) : 32*(n+1)^3*(y-x)=-(48*n^2+74*n+29)*x := by
  have e := hyper_operator_carrier n x y h
  grind
theorem hyper_successor_unique (n x y z : Int) (hn : 0 ≤ n) (hy : 32*(n+1)^3*y=(4*n+1)*(2*n+1)*(4*n+3)*x) (hz : 32*(n+1)^3*z=(4*n+1)*(2*n+1)*(4*n+3)*x) : y=z := by
  have e : (32*(n+1)^3)*(y-z)=0 := by grind
  have hp : 0 < 32*(n+1)^3 := by
    exact Int.mul_pos (by decide) (Int.pow_pos (by omega))
  rcases Int.mul_eq_zero.mp e with h|h
  · omega
  · omega
#print axioms hyper_displacement_expanded
#print axioms hyper_successor_unique
-- Next coefficient family: parameters 1/2,1/2,1/2.
theorem half_hyper_carrier (n x y : Int) (h : 8*(n+1)^3*y=(2*n+1)^3*x) : 8*(n+1)^3*(y-x)=-(12*n^2+18*n+7)*x := by grind
theorem half_hyper_reverse (n x y : Int) (h : 8*(n+1)^3*(y-x)=-(12*n^2+18*n+7)*x) : 8*(n+1)^3*y=(2*n+1)^3*x := by grind
theorem half_weight_exact (w : Int) : (Exists fun n : Int => 0 ≤ n ∧ 6*n+1=w) ↔ 1 ≤ w ∧ w%6=1 := by
  constructor
  · rintro ⟨n,hn,hw⟩; omega
  · intro h; exact ⟨w/6,by omega,by omega⟩
#print axioms half_hyper_carrier
#print axioms half_hyper_reverse
#print axioms half_weight_exact
-- Shared coefficient carrier, retaining parameter-specific factors.
theorem hyper_shared_carrier (d p a b : Int) (h : d*b=p*a) : d*(b-a)=(p-d)*a := by grind
theorem hyper_shared_reverse (d p a b : Int) (h : d*(b-a)=(p-d)*a) : d*b=p*a := by grind
theorem hyper_shared_unique (d p a b c : Int) (hd : d ≠ 0) (hb : d*b=p*a) (hc : d*c=p*a) : b=c := by
  have e : d*(b-c)=0 := by grind
  rcases Int.mul_eq_zero.mp e with h|h
  · exact False.elim (hd h)
  · omega
theorem hyper_shared_quarter (n a b : Int) (h : 32*(n+1)^3*b=(4*n+1)*(2*n+1)*(4*n+3)*a) : 32*(n+1)^3*(b-a)=((4*n+1)*(2*n+1)*(4*n+3)-32*(n+1)^3)*a := hyper_shared_carrier _ _ _ _ h
theorem hyper_shared_half (n a b : Int) (h : 8*(n+1)^3*b=(2*n+1)^3*a) : 8*(n+1)^3*(b-a)=((2*n+1)^3-8*(n+1)^3)*a := hyper_shared_carrier _ _ _ _ h
#print axioms hyper_shared_carrier
#print axioms hyper_shared_reverse
#print axioms hyper_shared_unique
#print axioms hyper_shared_quarter
#print axioms hyper_shared_half
-- Degree-three modular equation: algebraic carrier for fourth-root terms.
theorem modular_three_carrier (u v : Int) (h : u+v=1) : v-u=1-2*u := by omega
theorem modular_three_power (u v : Int) (h : u+v=1) : u^4-v^4=(u-v)*(1-2*u*v) := by grind
theorem modular_three_recover (u v r : Int) (h : u+v=1) (hr : v-u=r) : 2*u=1-r ∧ 2*v=1+r := by omega
theorem modular_three_scaled (s u v : Int) (h : u+v=s) : u^4-v^4=(u-v)*s*(s*s-2*u*v) := by grind
#print axioms modular_three_carrier
#print axioms modular_three_power
#print axioms modular_three_recover
#print axioms modular_three_scaled
-- Recover scaled complementary coordinates and their exact parity subset.
theorem modular_scaled_exact (s r : Int) : (Exists fun a : Int => Exists fun b : Int => a+b=s ∧ b-a=r) ↔ s%2=r%2 := by
  constructor
  · rintro ⟨a,b,hs,hr⟩; omega
  · intro h; exact ⟨(s-r)/2,(s+r)/2,by omega,by omega⟩
theorem modular_scaled_recovery (a b : Int) : ((a+b-(b-a))/2,(a+b+(b-a))/2)=(a,b) := by
  congr <;> omega
theorem modular_scaled_power_displacement (a b s r : Int) (hs : a+b=s) (hr : b-a=r) : 2*(b^4-a^4)=r*s*(s*s+r*r) := by grind
#print axioms modular_scaled_exact
#print axioms modular_scaled_recovery
#print axioms modular_scaled_power_displacement
theorem modular_pair_injective (a b : Int × Int) (h : (a.1+a.2,a.2-a.1)=(b.1+b.2,b.2-b.1)) : a=b := by
  have hs := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  apply Prod.ext <;> omega
theorem modular_pair_kernel (s : (Int × Int) -> Prop) (a : Int × Int) : Growth.image (fun p : Int × Int => (p.1+p.2,p.2-p.1)) s (a.1+a.2,a.2-a.1) ↔ s a := Growth.recover _ modular_pair_injective s a
theorem modular_pair_cycle (a b n k : Nat) (h : a ≤ b) (s : (Int × Int) -> Prop) :
    (b:Int)-(a:Int)=(b-a:Nat) ∧
    (Growth.image (fun p : Int × Int => (p.1+p.2,p.2-p.1)) s ((a:Int)+b,(b:Int)-a) ↔ s (a,b)) ∧
    SignalY.Recovery.encode n (SignalY.Recovery.truncate n k (SignalY.Recovery.decode (k+n) (b-a))) = (b-a)%3^n ∧
    SignalY.Recovery.encode (SignalY.FastWidth.width (b-a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (b-a)) (b-a)) = b-a := by
  refine ⟨by omega, modular_pair_kernel s (a,b), ?_, SignalY.FastRecovery.exact_recovery _⟩
  rw [SignalY.Recovery.truncate_decode, SignalY.Recovery.encode_decode_mod]
#print axioms modular_pair_kernel
#print axioms modular_pair_cycle
end RamanujanIntake