import Cube
namespace Eight
def excess : (n : ℕ) → (Fin n → ℤ) → ℤ → ℕ
  | 0, _, z => z.toNat
  | n+1, t, z => excess n (fun i => t i.succ) (z+t 0) +
      excess n (fun i => t i.succ) (z-t 0)
noncomputable section
theorem excess_eq (n : ℕ) (t : Fin n → ℤ) (z : ℤ) :
    (excess n t z : ℝ) =
    ∑ x : Fin n → Bool, max ((z : ℝ) + ∑ i, (t i : ℝ)*sign (x i)) 0 := by
  induction n generalizing z with
  | zero =>
    simp [excess]
    exact_mod_cast (show (z.toNat : ℤ) = max z 0 by omega)
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [excess,Nat.cast_add,ih,ih,← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [e,Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      sign,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,Int.cast_add,Int.cast_sub]
    simp only [sub_eq_add_neg,add_assoc]
theorem support (S : Finset Cube) (t : Fin 8 → ℤ) (z : ℤ) :
    (∑ i, (t i : ℝ) * coord S i) ≤ (z : ℝ)*S.card + excess 8 t (-z) := by
  rw [excess_eq,Int.cast_neg]
  let f := fun x : Cube => -(z : ℝ) + ∑ i, (t i : ℝ)*sign (x i)
  have e : ∑ x ∈ S, f x = -(z : ℝ)*S.card + ∑ i, (t i : ℝ)*coord S i := by
    simp only [f,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,coord,Finset.mul_sum]
    rw [Finset.sum_comm (s:=S),mul_comm (S.card : ℝ)]
  have l : ∑ x ∈ S, f x ≤ ∑ x, max (f x) 0 :=
    (Finset.sum_le_sum (fun x _ => le_max_left (f x) 0)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => le_max_right _ _))
  rw [e] at l
  unfold f at l
  linarith
end
end Eight
