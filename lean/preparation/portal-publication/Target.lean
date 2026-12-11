import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A : Matrix (Fin 8) (Fin 8) ℝ,
    (∀ i : Fin 8, Finset.univ.sum (fun j : Fin 8 => (A i j) ^ 2) = 1) →
      ((2 : ℝ) ^ (8 : ℕ))⁻¹ *
        Finset.univ.sum (fun x : Fin 8 → Bool =>
          ‖Matrix.mulVec A (fun j => if x j then (1 : ℝ) else -1)‖) ≤ 2
