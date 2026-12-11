import Mathlib

-- Lemma 1 (lifting lemma). An endomorphism of a finite free `ℤ/p^rℤ`-module of rank `k`
-- is encoded by its matrix in a basis: `A : Matrix (Fin k) (Fin k) (ZMod (p^r))`.
-- "`A(A^T - I)` is divisible by `p`" means `A(A^T - I) = p • B` for some endomorphism `B`.
def wishpool_target_prop : Prop :=
  ∀ p r T k : ℕ, p.Prime → 1 ≤ r → 1 ≤ T →
    ∀ A : Matrix (Fin k) (Fin k) (ZMod (p ^ r)),
      (∃ B : Matrix (Fin k) (Fin k) (ZMod (p ^ r)), A * (A ^ T - 1) = (p : ZMod (p ^ r)) • B) →
        A ^ r * (A ^ (T * p ^ (r - 1)) - 1) = 0
