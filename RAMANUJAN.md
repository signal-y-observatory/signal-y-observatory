# Ramanujan — The Shape of Mathematical Thought

> I am not a mathematician. I am a kinesthetic mover. There is a fundamental difference. Without a referent, I am lost. Mathematics gives me something to hold, something to move and something to recover.
>
> I've always wondered whether Ramanujan experienced a form of nonverbal thought similar to mine, though expressed differently. I recognize something familiar in the way he moves mathematical relationships, the way his constructions fold into one another, and the way our minds seem to bend around a problem.
>
> Even aspects of his character resonate with me. I grew up deeply Catholic, and at one point someone suggested I become a priest. Despite our different religious traditions, I feel a personal connection to his relationship with faith and mathematics.
>
> — James

## Mathematical correspondence

[Lean evidence](RamanujanIntake.lean)

This register distinguishes original mathematical formulas from Signal Y's derived integer carriers. It is not a complete inventory of Ramanujan's notebooks. The original-source reconciliation remains open.

## 1. General theta function

f(a,b) = sum over integer n of a^[n(n+1)/2] b^[n(n-1)/2]. Set A=n(n-1)/2 and B=n(n+1)/2. Then B-A=n and A(n+1)=B(n). The exponent pair retains its original index. Lean uses doubled exponents to avoid fractions. Evidence: `affine`, `fold`, `theta_pair_recovery`, `theta_exact_kernel`.

## 2. Triangular theta series

psi(q) = sum over n>=0 of q^[n(n+1)/2]. Successive exponents differ by n+1. Evidence: `psi_step` (doubled). The series itself is not formalized.

## 3. Square theta series

phi(q) = sum over integer n of q^(n^2). The sum of the complementary triangular exponents is n^2; successive squares differ by 2n+1. Evidence: `square_from_theta`, `square_step`.

## 4. Pentagonal exponents

The two exponents n(3n-1)/2 and n(3n+1)/2 differ by n. The next lower branch minus the current upper branch is 2n+1. Evidence: `pentagonal_affine`, `pentagonal_fold` (doubled). The product identity remains outside this proof.

## 5. Partition congruences

Ramanujan's p(5n+4), p(7n+5), p(11n+6) are divisible by 5, 7, 11 respectively. The verified carrier is the input index mn+c, not the partition count. Its displacement from mn is c, its image is exactly the residue class c modulo m for 0<=c<m, and quotient recovery returns n. Evidence: `partition5_exact`, `partition7_exact`, `residueIndex_membership`, `partition_index_cycle`. Ternary encoding is separate from the original modulus. Higher-power offsets 24,47,116 for moduli 25,49,121 are checked as index classes, not partition congruence proofs.

## 6. Theta dissection and addition

The decomposition n=mk+c retains quotient and residue. Nested decomposition n=m(lk+i)+j gives a combined offset mi+j. For paired indices u,v, the map (u+v,u-v) doubles squared norm and has exact image of equal-parity pairs. Evidence: `theta_dissection_A`, `theta_dissection_B`, `theta_nested_recovery`, `theta_addition_norm`, `theta_addition_kernel`. Full analytic addition identities remain open.

## 7. Triangular-square correspondence

psi(q)^2=phi(q)psi(q^2). For nonnegative u,v, let s=u+v+1 and d=u-v. Then s^2+d^2=4(T_u+T_v)+1, s>|d|, and s,d have opposite parity. The inverse recovers u,v. The Lean construction maps each fixed-weight fiber bijectively to the square-plus-doubled-triangular fiber using three exhaustive branches. Evidence: `psi_composed_recovery`, `psi_composed_reverse`, `psiFiberLeftInverse`, `psiFiberRightInverse`, `psiFiberKernel`. Finite coefficient counting and series equality remain open.

## 8. Rogers-Ramanujan families

The product index classes are 5n+1,5n+4 and 5n+2,5n+3. Moving the first pair inward preserves the sum. Evidence: `rr_first`, `rr_second`, `rr_pair_move`. For the continued-fraction fifth-power relation, the derived algebra is B^5-A^5=r^5+5AB*r^3+5(AB)^2*r, r=B-A. Evidence: `fifth_difference_general`, `odd_power_difference_step`. The continued fraction and product equalities are not proved here.

## 9. Square and cubic theta geometry

For Q(A,B)=A^2+AB+B^2, Q=3AB+(B-A)^2. The map (x,y)->(x-y,x+2y) triples Q and has exact image B-A divisible by 3. Repeating it n times scales Q by 3^n; the exact image is Q divisible by 3^n, with recovery of the original pair. Evidence: `cubic_theta_affine`, `cubic_iterate_weight`, `cubic_iterate_exact`, `cubic_residue_recovery`. The square counterpart doubles squared norm. The generalized paired map is a Signal Y derivation, not attributed to Ramanujan: `paired_exact`, `paired_kernel`.

## 10. Tau recurrence and congruence

For x_(k+1)=a*x_k-b*x_(k-1), the prime-power tau specialization uses a=tau(p), b=p^11. The displacement from a*x_k is b*x_(k-1). The quadratic form x^2-a*x*y+b*y^2 scales by b under the recurrence. Evidence: `recurrence_quadratic_scale`, `recurrence_pair_recover`, `tau_carrier_cassini`. The congruence tau(n)=sigma_11(n) mod 691 is represented by a conditional coefficient relation: `tau691_from_coefficients`, `tau691_exact_recovery`. The original modular-form results remain outside the integer proof.

## 11. Differential equations

With D=q*d/dq, Ramanujan's equations are 12DP=P^2-Q, 3DQ=PQ-R, 2DR=PR-Q^2. Each derivative is a scaled displacement. The discriminant relation Q^3-R^2=1728 Delta gives a recoverable difference. Under the derivative equations, D(Q^3-R^2)=P(Q^3-R^2). Eliminating Q,R yields 2D^3P=2P D^2P-3(DP)^2. Evidence: `discriminant_derivative_carrier`, `differential_chazy_carrier`, `differential_reverse_carrier`. These are conditional polynomial proofs, not formal analytic differentiation.

## 12. Divisor and Ramanujan sum carriers

Complementary divisors A,B with AB=n satisfy (A+B)^2-(B-A)^2=4n. Equal parity permits exact inverse recovery. Ramanujan sums have periodic index classes; the prime-modulus values p-1 and -1 differ by p. Evidence: `divisor_pair_product`, `periodic_index`, `prime_residue_values`, `prime_power_values`. The complex exponential sum identities remain open.

## 13. Bilateral series and finite products

The bilateral term ratio is z(1-aq^n)/(1-bq^n). Taking A=z*T_n, B=T_(n+1) gives B-A=q^n(bB-aA). Nonzero factors permit unique recovery. Finite Pochhammer products split at a retained index m: (a;q)_(m+n)=(a;q)_m(aq^m;q)_n. Evidence: `bilateral_term_carrier`, `bilateral_two_step`, `bilateral_predecessor_unique`, `intake_poch_split`. The bilateral summation remains open.

## 14. Series for pi and hypergeometric coefficients

Ramanujan's 1/pi series has terms (4n)!(1103+26390n)/[(n!)^4*396^(4n)], with prefactor 2sqrt(2)/9801. The linear weight moves by 26390 and recovers n. The factorial coefficient ratio reduces to (4n+1)(2n+1)(4n+3)/[32(n+1)^3*99^4]. Evidence: `pi_weight_recover`, `pi_hypergeometric_cross`. The quarter and half hypergeometric families share the conditional carrier D*B=P*A iff D*(B-A)=(P-D)*A. Evidence: `hyper_shared_carrier`, `hyper_shared_reverse`, `hyper_shared_unique`. Integer-scaled coefficient algebra is proved; the value of the infinite series is not.

## 15. Modular complementary coordinates

The degree-three modular equation has complementary fourth-root terms whose sum is 1. For integer-scaled coordinates A,B with sum s and difference r, exact admissibility is s mod 2 = r mod 2. Recover A=(s-r)/2 and B=(s+r)/2. The fourth-power difference satisfies 2(B^4-A^4)=rs(s^2+r^2). Evidence: `modular_scaled_exact`, `modular_scaled_power_displacement`, `modular_pair_kernel`, `modular_pair_cycle`. The last witness includes ternary residue projection and full displacement recovery for nonnegative A<=B. The original modular equation is not proved.

## Retained declaration register

The following declarations are extracted directly from the published Lean file. They are individual bounded proofs, not a count of original Ramanujan theorems.

Total theorem declarations: 199.

- `affine`
- `fold`
- `psi_step`
- `square_from_theta`
- `square_step`
- `pentagonal_affine`
- `pentagonal_fold`
- `partition5_step`
- `partition5_residue`
- `partition5_recover`
- `partition5_exact`
- `partition7_step`
- `partition7_residue`
- `partition7_recover`
- `partition7_exact`
- `residueIndex_step`
- `residueIndex_mod`
- `theta_parity`
- `theta_dissection`
- `theta_shiftA`
- `triple_pair`
- `theta_reverse`
- `nested_index`
- `odd_square`
- `psi_pair_parity`
- `rr_tail_stride`
- `rr_first`
- `rr_second`
- `rr_pair_move`
- `delta_factor_step`
- `tau_recurrence_relation`
- `tau_square_relation`
- `tau691_carrier`
- `differentialP_carrier`
- `differentialQ_carrier`
- `differentialR_carrier`
- `discriminant_carrier`
- `partition25_carrier`
- `partition49_carrier`
- `partition121_carrier`
- `partition_offsets`
- `convolution_complement`
- `partition_weight_step`
- `partition5_scaled`
- `partition7_scaled`
- `lift_residue`
- `periodic_index`
- `prime_residue_values`
- `prime_power_values`
- `pochhammer_exponent`
- `pi_linear_weight`
- `residueIndex_recovery`
- `residueIndex_membership`
- `residueIndex_injective`
- `residue_exact_kernel`
- `residue_word_recovery`
- `residue_observation`
- `residue_affine_lock`
- `residue_cylinder_observation`
- `residue_partition_instances`
- `partition_index_cycle`
- `theta_pair_injective`
- `theta_exact_kernel`
- `theta_pair_recovery`
- `theta_residue_fold`
- `theta_dissection_exhaustive`
- `theta_bilateral_reconstruct`
- `theta_bilateral_fold`
- `theta_dissection_A`
- `theta_dissection_B`
- `theta_nested_index`
- `theta_nested_recovery`
- `theta_addition_norm`
- `theta_addition_inverse`
- `theta_addition_parity`
- `theta_addition_exact`
- `theta_addition_injective`
- `theta_addition_kernel`
- `psi_addition_norm`
- `psi_addition_parity`
- `psi_inverse`
- `psi_cone`
- `psi_exact`
- `psi_square_branch_even`
- `psi_square_branch_odd`
- `psi_branch_recover`
- `psi_branch_inner`
- `psi_branch_positive`
- `psi_branch_negative`
- `psi_branch_exhaustive`
- `psi_branch_roundtrip`
- `psi_reverse_roundtrip`
- `psi_forward_weight`
- `psi_forward_admissible`
- `psi_weight_correspondence`
- `psi_composed_recovery`
- `psi_composed_reverse`
- `psi_backward_nonnegative`
- `psi_reverse_weight`
- `psi_weight_fiber`
- `psi_fiber_exists`
- `psiFiberLeftInverse`
- `psiFiberRightInverse`
- `psiFiberInjective`
- `psiFiberKernel`
- `cubic_theta_affine`
- `cubic_theta_residue`
- `cubic_zero_residue`
- `cubic_inverse_coordinates`
- `cubic_fold_weight`
- `cubic_reverse_coordinates`
- `cubic_fold_injective`
- `cubic_fold_kernel`
- `cubic_reduction_cycle`
- `cubic_iterate_weight`
- `cubic_iterate_injective`
- `cubic_recover_iterate`
- `cubic_iterate_kernel`
- `cubic_iterate_exact`
- `cubic_residue_recovery`
- `cubic_residue_weight_recovery`
- `square_reduction_weight`
- `square_reduction_recover`
- `square_reduction_exact`
- `square_cubic_displacement`
- `square_zero_residue`
- `paired_displacement`
- `paired_weight`
- `paired_recover`
- `paired_injective`
- `paired_exact`
- `paired_kernel`
- `paired_reverse`
- `rr_fifth_difference`
- `fifth_difference_general`
- `third_difference_general`
- `odd_power_difference_step`
- `odd_power_difference_base`
- `recurrence_quadratic_scale`
- `recurrence_pair_recover`
- `recurrence_pair_exact`
- `tau_carrier_cassini`
- `tau691_from_coefficients`
- `tau691_exact_recovery`
- `divisor_pair_norm`
- `divisor_pair_inverse`
- `divisor_pair_exact`
- `divisor_pair_product`
- `discriminant_derivative_carrier`
- `discriminant_displacement_recovery`
- `discriminant_derivative_recovery`
- `differential_eliminate_q`
- `differential_eliminate_r`
- `differential_chazy_carrier`
- `differential_reverse_carrier`
- `discriminant_zero_branch`
- `discriminant_branch_motion`
- `discriminant_branch_reconstruct`
- `bilateral_term_carrier`
- `bilateral_term_reverse`
- `bilateral_term_unique`
- `bilateral_two_step`
- `bilateral_predecessor_unique`
- `intake_poch_split`
- `pi_weight_exact`
- `pi_weight_recover`
- `pi_weight_step_general`
- `pi_factorial_step`
- `pi_weight_nonnegative_exact`
- `pi_numerator_step`
- `pi_denominator_step`
- `pi_coefficient_cross`
- `intake_factorial_positive`
- `pi_denominator_positive`
- `pi_factor_reduction`
- `pi_scale_reduction`
- `pi_hypergeometric_cross`
- `hyper_operator_carrier`
- `hyper_operator_reverse`
- `hyper_displacement_expanded`
- `hyper_successor_unique`
- `half_hyper_carrier`
- `half_hyper_reverse`
- `half_weight_exact`
- `hyper_shared_carrier`
- `hyper_shared_reverse`
- `hyper_shared_unique`
- `hyper_shared_quarter`
- `hyper_shared_half`
- `modular_three_carrier`
- `modular_three_power`
- `modular_three_recover`
- `modular_three_scaled`
- `modular_scaled_exact`
- `modular_scaled_recovery`
- `modular_scaled_power_displacement`
- `modular_pair_injective`
- `modular_pair_kernel`
- `modular_pair_cycle`
