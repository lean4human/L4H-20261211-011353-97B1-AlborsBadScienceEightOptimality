import Cube
namespace Eight
noncomputable section
open Matrix
abbrev Mat := Matrix (Fin 8) (Fin 8) ℝ
abbrev Label := Fin 8 × Bool
def row (A : Mat) (r : Label) := fun j => sign r.2 * A r.1 j
theorem attains (A : Mat) (x : Cube) :
    ∃ r : Label, dotProduct (row A r) (sign ∘ x) = ‖A *ᵥ (sign ∘ x)‖ := by
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (A *ᵥ (sign ∘ x))).1
  have eq : ‖A *ᵥ (sign ∘ x)‖ = |dotProduct (A i) (sign ∘ x)| := by
    simpa only [Real.norm_eq_abs, Matrix.mulVec] using hi.symm
  rw [eq]
  by_cases h : 0 ≤ dotProduct (A i) (sign ∘ x)
  · exact ⟨(i,true),by rw [abs_of_nonneg h]; simp only [dotProduct,row,show sign true=1 by rfl,one_mul]⟩
  refine ⟨(i,false),?_⟩
  rw [abs_of_neg (lt_of_not_ge h)]
  simp only [row,show sign false = -1 by rfl,one_mul,dotProduct,neg_mul,Finset.sum_neg_distrib]
def winner (A : Mat) (x : Cube) := Classical.choose (attains A x)
def cell (A : Mat) (r : Label) : Finset Cube := Finset.univ.filter (fun x => winner A x = r)
theorem values (A : Mat) : (∑ x : Cube, ‖A *ᵥ (sign ∘ x)‖) =
    ∑ r, dotProduct (row A r) (coord (cell A r)) := by
  rw [← Finset.sum_fiberwise Finset.univ (winner A) (fun x => ‖A *ᵥ (sign ∘ x)‖)]
  apply Finset.sum_congr rfl
  intro r _
  simp only [dotProduct,coord,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=cell A r)]
  apply Finset.sum_congr rfl
  intro x hx
  have e := (Finset.mem_filter.mp hx).2
  rw [← e]
  exact (Classical.choose_spec (attains A x)).symm
theorem cards (A : Mat) : ∑ r, ((cell A r).card : ℝ) = 256 := by
  have e := Finset.sum_fiberwise Finset.univ (winner A) (fun _ => (1:ℝ))
  simpa [cell,Cube,Finset.sum_const,Fintype.card_fun] using e
theorem boundAll (hb : ∀ S : Finset Cube, 4*mass S ≤ (3*(S.card:ℝ)+16)^2)
    (A : Mat) (unit : ∀ i, ∑ j, (A i j)^2 = 1) :
    ((2 : ℝ)^8)⁻¹ * ∑ x : Cube, ‖A *ᵥ (sign ∘ x)‖ ≤ 2 := by
  have aux (r : Label) :
      2 * dotProduct (row A r) (coord (cell A r)) ≤ 3*((cell A r).card:ℝ)+16 := by
    have u : ∑ j, row A r j ^ 2 = 1 := by
      simp only [row,mul_pow,show (sign r.2)^2=1 by cases r.2 <;> norm_num [sign],one_mul,unit]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (row A r) (coord (cell A r))
    rw [u,one_mul] at h
    change dotProduct (row A r) (coord (cell A r)) ^ 2 ≤ mass (cell A r) at h
    nlinarith [hb (cell A r), Nat.cast_nonneg (α:=ℝ) (cell A r).card]
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => aux r)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,cards] at tot
  norm_num [Label] at tot
  rw [values]
  norm_num
  linarith
end
end Eight
