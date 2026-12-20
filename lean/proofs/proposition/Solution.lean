import Target

/- Ma and Zhang, Explicit onsets and residue certificates for Bala's
   totient-square period problem after Su, v2, Lemma 1.
   Lift by one factor at a time using a geometric sum. -/

private theorem liftSum {R : Type} [Ring R] (A : R) (p T m : ℕ)
    (h : ∃ B, A * (A ^ T - 1) = p • B) :
    ∃ C, A * (∑ i ∈ Finset.range p, (A ^ (T * m)) ^ i) = p • C := by
  obtain ⟨B, hB⟩ := h
  let D := fun i : ℕ => B * ∑ j ∈ Finset.range (m * i), (A ^ T) ^ j
  have term (i : ℕ) : A * (A ^ (T * m)) ^ i = A + p • D i := by
    change A * (A ^ (T * m)) ^ i = A + p • (B * ∑ j ∈ Finset.range (m * i), (A ^ T) ^ j)
    rw [pow_mul A, ← pow_mul, ← smul_mul_assoc, ← hB, mul_assoc, mul_geom_sum, mul_sub, mul_one]
    abel
  refine ⟨A + ∑ i ∈ Finset.range p, D i, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.smul_sum, smul_add]

private theorem liftPowers {R : Type} [Ring R] (A : R) (p T : ℕ)
    (h : ∃ B, A * (A ^ T - 1) = p • B) (n : ℕ) :
    ∃ C, A ^ (n+1) * (A ^ (T * p ^ n) - 1) = (p ^ (n+1)) • C := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := liftSum A p T (p^n) h
    have comm : A * (A ^ (T * p ^ n) - 1) = (A ^ (T * p ^ n) - 1) * A := by
      rw [mul_sub, sub_mul, one_mul, mul_one, ← pow_succ, ← pow_succ']
    refine ⟨C * D, ?_⟩
    rw [pow_succ p n, ← Nat.mul_assoc T, pow_mul A (T * p ^ n), ← mul_geom_sum,
      pow_succ A (n+1), mul_assoc, ← mul_assoc A, comm, mul_assoc (A ^ (T * p ^ n) - 1),
      ← mul_assoc, hC, hD, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ p (n+1)]

theorem wishpool_solution : wishpool_target_prop := by
  intro p r T k _ hr _ A h
  have hyp : ∃ B, A * (A ^ T - 1) = p • B := by
    obtain ⟨B,hB⟩ := h
    exact ⟨B, by rw [hB, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨C,hC⟩ := liftPowers A p T hyp (r-1)
  rw [Nat.sub_add_cancel hr, ← Nat.cast_smul_eq_nsmul (ZMod (p^r)), ZMod.natCast_self,
    zero_smul] at hC
  exact hC
