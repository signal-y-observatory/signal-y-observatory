# Ramanujan

## Mathematical correspondence

Start with a pair of numbers. Watch what changes when the pair moves, and what can still be recovered afterward.

$$B-A=r$$

This is a partial inventory; original-source reconciliation remains open. The examples below distinguish Ramanujan's formulas from the integer constructions checked in [Lean](RamanujanIntake.lean). The latter do not by themselves establish the original infinite-series identities.

[Midpoint audit](proofs/MIDPOINTS.md): preserve the checked finite relation and the independently unresolved original formula.

## Routes by operation

- **Translation and coordinate recovery:** [triangular exponents](#1-two-triangles-one-square), [sum and difference](#3-changing-coordinates-without-losing-the-pair), [moving inward](#4-moving-inward), [complementary coordinates](#11-returning-to-complementary-coordinates).
- **Residue and divisor witnesses:** [repeating classes](#2-selecting-a-repeating-class), [complementary divisors](#8-recovering-complementary-divisors).
- **Iterated transport:** [geometric fold](#5-repeating-a-geometric-fold), [recurrence](#6-moving-through-a-recurrence), [successive terms](#9-from-one-term-to-the-next).
- **Additional analytic structure:** [derivative relations](#7-differences-become-derivatives), [series for pi](#10-a-series-for-pi). Coefficient identities and infinite-series evaluation are separate gates.

[Repository-wide affine proof map](proofs/README.md).

## 1. Two triangles, one square

Ramanujan's general theta function is

$$f(a,b)=\sum_{n\in\mathbb Z}a^{n(n+1)/2}b^{n(n-1)/2}.$$

Separate the exponents:

$$A_n=\frac{n(n-1)}2,\qquad B_n=\frac{n(n+1)}2.$$

![Triangular exponents forming a square](assets/ramanujan/triangles.svg)

| Index | A | B | Difference | Sum |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | 1 |
| 2 | 1 | 3 | 2 | 4 |
| 3 | 3 | 6 | 3 | 9 |
| 4 | 6 | 10 | 4 | 16 |

Subtract to recover the index; add to recover its square.

$$B_n-A_n=n,\qquad A_n+B_n=n^2.$$

The endpoint becomes the next starting point: $A_{n+1}=B_n$. This connects the triangular series $\psi(q)=\sum_{n\ge0}q^{n(n+1)/2}$ with the square exponents in $\phi(q)=\sum_{n\in\mathbb Z}q^{n^2}$.

The pentagonal exponents extend the same pair by adding $n^2$ to both coordinates. Their difference is still $n$; the gap to the next pair is $2n+1$.

Evidence: affine, fold, psi_step, square_from_theta, pentagonal_affine, pentagonal_fold (integer-scaled where needed).

## 2. Selecting a repeating class

Ramanujan's partition congruences select particular positions in the integer sequence:

$$p(5n+4)\equiv0\pmod5,\quad p(7n+5)\equiv0\pmod7,\quad p(11n+6)\equiv0\pmod{11}.$$

![Partition index classes](assets/ramanujan/residues.svg)

For example, the first class selects 4, 9, 14, 19, and so on. Write the position as $mn+c$. Subtract $mn$ to recover the offset $c$; divide by $m$ to recover the index $n$ when $0\le c<m$.

The same operation can be repeated: $n=m(\ell k+i)+j$. The combined offset is $mi+j$. This connects partition index classes to theta dissection. The higher-power offsets 24, 47 and 116 belong to moduli 25, 49 and 121 respectively.

Evidence: partition_index_cycle, residueIndex_membership, theta_nested_recovery. These establish the index geometry, not divisibility of the partition counts. Ternary encoding is a separate recovery operation.

## 3. Changing coordinates without losing the pair

Let $s=u+v$ and $d=u-v$. The transformation doubles squared norm:

$$s^2+d^2=2(u^2+v^2).$$

![Sum and difference coordinates](assets/ramanujan/coordinates.svg)

The inverse is $u=(s+d)/2$, $v=(s-d)/2$. Integer recovery requires equal parity.

For Ramanujan's identity $\psi(q)^2=\phi(q)\psi(q^2)$, shift the sum coordinate by one instead. With $T_u=u(u+1)/2$,

$$s=u+v+1,\quad d=u-v,\quad s^2+d^2=4(T_u+T_v)+1.$$

Now the coordinates have opposite parity. The Lean construction recovers the two nonnegative triangular indices and gives a reversible correspondence with square-plus-doubled-triangular representations at fixed weight.

Evidence: theta_addition_kernel, psiFiberLeftInverse, psiFiberRightInverse, psiFiberKernel. Series equality and finite coefficient counting remain open.

## 4. Moving inward

The Rogers-Ramanujan product classes select two pairs in each block of five:

![Complementary residue pairs](assets/ramanujan/inward.svg)

The pair $(5n+1,5n+4)$ moves inward to $(5n+2,5n+3)$. The sum remains fixed while the gap decreases from three to one.

A different relationship appears in the fifth-power expression associated with the continued fraction. Set $r=B-A$:

$$B^5-A^5=r^5+5ABr^3+5(AB)^2r.$$

Here the product and displacement determine the power difference. Evidence: rr_pair_move, fifth_difference_general, odd_power_difference_step. The continued fraction and product identities themselves remain open.

## 5. Repeating a geometric fold

For the cubic theta quadratic form,

$$Q(A,B)=A^2+AB+B^2=3AB+(B-A)^2.$$

The transformation $(x,y)\mapsto(x-y,x+2y)$ multiplies this weight by three.

![Cubic lattice expansion](assets/ramanujan/cubic.svg)

The inverse is $x=(2A+B)/3$, $y=(B-A)/3$. It is integral exactly when the displacement is divisible by three. Repeating the expansion $n$ times multiplies the weight by $3^n$; the exact image consists of pairs whose weight is divisible by $3^n$.

The square counterpart $(x,y)\mapsto(x-y,x+y)$ doubles squared norm. Signal Y also derives a generalized paired transformation; that extension is not attributed to Ramanujan.

Evidence: cubic_iterate_weight, cubic_iterate_exact, cubic_residue_recovery, square_reduction_weight, paired_kernel.

## 6. Moving through a recurrence

The prime-power tau recurrence has the form

$$x_{k+1}=ax_k-bx_{k-1},\qquad a=\tau(p),\quad b=p^{11}.$$

![Recurrence movement](assets/ramanujan/recurrence.svg)

The next pair retains the current term. The difference $ax_k-x_{k+1}$ recovers the scaled previous term. For nonzero $b$, division recovers that term.

The quadratic form $x^2-axy+by^2$ scales by $b$ at each step. The congruence $\tau(n)\equiv\sigma_{11}(n)\pmod{691}$ is represented separately by a conditional coefficient relation.

Evidence: recurrence_quadratic_scale, recurrence_pair_recover, tau_carrier_cassini, tau691_from_coefficients. The original modular-form results are not proved here.

## 7. Differences become derivatives

With $D=q\,d/dq$, Ramanujan's differential equations read

$$12DP=P^2-Q,\qquad 3DQ=PQ-R,\qquad 2DR=PR-Q^2.$$

![Differential relationships](assets/ramanujan/differential.svg)

Each derivative is a scaled difference. The discriminant supplies another recoverable difference:

$$Q^3-R^2=1728\Delta.$$

Using the derivative equations gives $D(Q^3-R^2)=P(Q^3-R^2)$. Eliminating the intermediate quantities gives $2D^3P=2P D^2P-3(DP)^2$.

Evidence: discriminant_derivative_carrier, differential_chazy_carrier, differential_reverse_carrier. These are conditional polynomial proofs rather than formal analytic differentiation.

## 8. Recovering complementary divisors

If $AB=n$, then $(A+B)^2-(B-A)^2=4n$. The sum and difference recover the pair under the parity condition in section 3.

Ramanujan sums supply a separate periodic construction: for prime modulus $p$, the values $p-1$ and $-1$ differ by $p$. Evidence: divisor_pair_product, periodic_index, prime_residue_values, prime_power_values. The complex exponential sum identities remain open.

## 9. From one term to the next

For the bilateral series, successive terms satisfy

$$\frac{T_{n+1}}{T_n}=z\frac{1-aq^n}{1-bq^n}.$$

Set $A=zT_n$ and $B=T_{n+1}$. Cross multiplication exposes $B-A=q^n(bB-aA)$. Nonzero factors permit unique recovery. Finite products retain a split point:

$$(a;q)_{m+n}=(a;q)_m(aq^m;q)_n.$$

Evidence: bilateral_term_carrier, bilateral_two_step, bilateral_predecessor_unique, intake_poch_split. The bilateral summation remains open.

## 10. A series for pi

$$\frac1\pi=\frac{2\sqrt2}{9801}\sum_{n\ge0}\frac{(4n)!(1103+26390n)}{(n!)^4 396^{4n}}.$$

Separate the linear weight $W_n=1103+26390n$ from the factorial coefficient $C_n=(4n)!/((n!)^4 396^{4n})$.

![Linear weight and coefficient movement](assets/ramanujan/pi.svg)

The weight moves by 26390. The coefficient moves by the ratio

$$\frac{C_{n+1}}{C_n}=\frac{(4n+1)(2n+1)(4n+3)}{32(n+1)^3 99^4}.$$

The full term ratio additionally includes $W_{n+1}/W_n$. The quarter and half hypergeometric families share the cross-multiplied form $DB=PA$, equivalently $D(B-A)=(P-D)A$.

Evidence: pi_weight_recover, pi_hypergeometric_cross, hyper_shared_carrier, hyper_shared_unique. The integer coefficient algebra does not prove the infinite sum's value.

## 11. Returning to complementary coordinates

The degree-three modular equation has complementary fourth-root terms summing to one. For integer-scaled coordinates with $s=A+B$ and $r=B-A$, the same inverse from section 3 returns:

$$A=(s-r)/2,\qquad B=(s+r)/2.$$

The fourth-power difference becomes

$$2(B^4-A^4)=rs(s^2+r^2).$$

The Lean witness preserves exact subset membership and ternary residue projection with full displacement recovery for nonnegative $A\le B$. Evidence: modular_scaled_exact, modular_scaled_power_displacement, modular_pair_kernel, modular_pair_cycle. The analytic modular equation remains open.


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
