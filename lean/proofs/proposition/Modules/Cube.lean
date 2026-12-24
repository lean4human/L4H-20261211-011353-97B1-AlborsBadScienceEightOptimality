import Mathlib
namespace Eight
noncomputable section
abbrev Cube := Fin 8 → Bool
def sign (b : Bool) : ℝ := if b then 1 else -1
def coord (S : Finset Cube) (i : Fin 8) := ∑ x ∈ S, sign (x i)
def mass (S : Finset Cube) := ∑ i, coord S i ^ 2
def changeSigns (S : Finset Cube) (p : Equiv.Perm (Fin 8)) (x : Cube) : Cube :=
  fun i => if coord S (p i) < 0 then !(x (p i)) else x (p i)
theorem inj (S : Finset Cube) (p : Equiv.Perm (Fin 8)) :
    Function.Injective (changeSigns S p) := by
  intro x y eq
  funext j
  obtain ⟨i,rfl⟩ := p.surjective j
  have := congrFun eq i
  unfold changeSigns at this
  split at this <;> simpa using this
theorem changed (S : Finset Cube) (p : Equiv.Perm (Fin 8)) (i : Fin 8) :
    coord (S.image (changeSigns S p)) i = |coord S (p i)| := by
  rw [coord]
  rw [Finset.sum_image (inj S p).injOn]
  by_cases e : coord S (p i) < 0
  · rw [abs_of_neg e]
    rw [coord,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [changeSigns,ite_eq_left e]
    cases x (p i) <;> simp [sign]
  rw [abs_of_nonneg (le_of_not_gt e),coord]
  simp only [changeSigns,ite_eq_right e]
theorem reduce (S : Finset Cube) :
    ∃ T : Finset Cube, T.card = S.card ∧ mass T = mass S ∧
      Antitone (coord T) ∧ ∀ i, 0 ≤ coord T i := by
  let f := fun i => |coord S i|
  let p := Tuple.sort (fun i => -f i)
  have h := Tuple.monotone_sort (fun i => -f i)
  refine ⟨S.image (changeSigns S p),Finset.card_image_of_injective _ (inj S p),?_,?_,?_⟩
  · unfold mass
    simp_rw [changed,sq_abs]
    exact Equiv.sum_comp p (fun j => coord S j ^ 2)
  · intro i j l
    rw [changed,changed]
    exact neg_le_neg_iff.mp (show -f (p i) ≤ -f (p j) from h l)
  · intro i; rw [changed]; exact abs_nonneg _
end
end Eight
