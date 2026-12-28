import Excess
import Algebra
namespace Eight
noncomputable section
theorem certificate8 : excess 8 ![1,0,0,0,0,0,0,0] (-1) = 0 := by decide +kernel
theorem row8 (S : Finset Cube) : 1 * coord S 0 ≤ 1 * (S.card : ℝ) + 0 := by
  have h := support S ![1,0,0,0,0,0,0,0] 1
  rw [certificate8] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate9 : excess 8 ![1,1,1,1,0,0,0,0] (-2) = 32 := by decide +kernel
theorem row9 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 ≤ 2 * (S.card : ℝ) + 32 := by
  have h := support S ![1,1,1,1,0,0,0,0] 2
  rw [certificate9] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate10 : excess 8 ![1,1,1,1,1,0,0,0] (-3) = 16 := by decide +kernel
theorem row10 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 ≤ 3 * (S.card : ℝ) + 16 := by
  have h := support S ![1,1,1,1,1,0,0,0] 3
  rw [certificate10] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate11 : excess 8 ![1,1,1,1,1,1,0,0] (-2) = 64 := by decide +kernel
theorem row11 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 ≤ 2 * (S.card : ℝ) + 64 := by
  have h := support S ![1,1,1,1,1,1,0,0] 2
  rw [certificate11] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate12 : excess 8 ![1,1,1,1,1,1,0,0] (-4) = 8 := by decide +kernel
theorem row12 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 ≤ 4 * (S.card : ℝ) + 8 := by
  have h := support S ![1,1,1,1,1,1,0,0] 4
  rw [certificate12] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate13 : excess 8 ![1,1,1,1,1,1,1,0] (-3) = 36 := by decide +kernel
theorem row13 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 ≤ 3 * (S.card : ℝ) + 36 := by
  have h := support S ![1,1,1,1,1,1,1,0] 3
  rw [certificate13] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate14 : excess 8 ![1,1,1,1,1,1,1,0] (-5) = 4 := by decide +kernel
theorem row14 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 ≤ 5 * (S.card : ℝ) + 4 := by
  have h := support S ![1,1,1,1,1,1,1,0] 5
  rw [certificate14] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate15 : excess 8 ![1,1,1,1,1,1,1,1] (-2) = 94 := by decide +kernel
theorem row15 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 2 * (S.card : ℝ) + 94 := by
  have h := support S ![1,1,1,1,1,1,1,1] 2
  rw [certificate15] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate16 : excess 8 ![1,1,1,1,1,1,1,1] (-4) = 20 := by decide +kernel
theorem row16 (S : Finset Cube) : 1 * coord S 0 + 1 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 4 * (S.card : ℝ) + 20 := by
  have h := support S ![1,1,1,1,1,1,1,1] 4
  rw [certificate16] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate17 : excess 8 ![2,2,1,1,1,1,1,1] (-4) = 64 := by decide +kernel
theorem row17 (S : Finset Cube) : 2 * coord S 0 + 2 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 4 * (S.card : ℝ) + 64 := by
  have h := support S ![2,2,1,1,1,1,1,1] 4
  rw [certificate17] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate18 : excess 8 ![2,2,1,1,1,1,1,1] (-6) = 16 := by decide +kernel
theorem row18 (S : Finset Cube) : 2 * coord S 0 + 2 * coord S 1 + 1 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 6 * (S.card : ℝ) + 16 := by
  have h := support S ![2,2,1,1,1,1,1,1] 6
  rw [certificate18] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate19 : excess 8 ![2,2,2,1,1,1,1,0] (-0) = 408 := by decide +kernel
theorem row19 (S : Finset Cube) : 2 * coord S 0 + 2 * coord S 1 + 2 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 ≤ 0 * (S.card : ℝ) + 408 := by
  have h := support S ![2,2,2,1,1,1,1,0] 0
  rw [certificate19] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate20 : excess 8 ![2,2,2,1,1,1,1,0] (-6) = 24 := by decide +kernel
theorem row20 (S : Finset Cube) : 2 * coord S 0 + 2 * coord S 1 + 2 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 ≤ 6 * (S.card : ℝ) + 24 := by
  have h := support S ![2,2,2,1,1,1,1,0] 6
  rw [certificate20] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate21 : excess 8 ![5,5,5,2,2,2,2,2] (-13) = 98 := by decide +kernel
theorem row21 (S : Finset Cube) : 5 * coord S 0 + 5 * coord S 1 + 5 * coord S 2 + 2 * coord S 3 + 2 * coord S 4 + 2 * coord S 5 + 2 * coord S 6 + 2 * coord S 7 ≤ 13 * (S.card : ℝ) + 98 := by
  have h := support S ![5,5,5,2,2,2,2,2] 13
  rw [certificate21] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate22 : excess 8 ![4,4,4,1,1,1,1,1] (-9) = 98 := by decide +kernel
theorem row22 (S : Finset Cube) : 4 * coord S 0 + 4 * coord S 1 + 4 * coord S 2 + 1 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 9 * (S.card : ℝ) + 98 := by
  have h := support S ![4,4,4,1,1,1,1,1] 9
  rw [certificate22] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate23 : excess 8 ![5,5,5,3,2,2,1,1] (-14) = 74 := by decide +kernel
theorem row23 (S : Finset Cube) : 5 * coord S 0 + 5 * coord S 1 + 5 * coord S 2 + 3 * coord S 3 + 2 * coord S 4 + 2 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 14 * (S.card : ℝ) + 74 := by
  have h := support S ![5,5,5,3,2,2,1,1] 14
  rw [certificate23] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate24 : excess 8 ![5,5,5,4,3,3,2,2] (-15) = 96 := by decide +kernel
theorem row24 (S : Finset Cube) : 5 * coord S 0 + 5 * coord S 1 + 5 * coord S 2 + 4 * coord S 3 + 3 * coord S 4 + 3 * coord S 5 + 2 * coord S 6 + 2 * coord S 7 ≤ 15 * (S.card : ℝ) + 96 := by
  have h := support S ![5,5,5,4,3,3,2,2] 15
  rw [certificate24] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem certificate25 : excess 8 ![5,5,5,2,1,1,1,1] (-13) = 76 := by decide +kernel
theorem row25 (S : Finset Cube) : 5 * coord S 0 + 5 * coord S 1 + 5 * coord S 2 + 2 * coord S 3 + 1 * coord S 4 + 1 * coord S 5 + 1 * coord S 6 + 1 * coord S 7 ≤ 13 * (S.card : ℝ) + 76 := by
  have h := support S ![5,5,5,2,1,1,1,1] 13
  rw [certificate25] at h
  norm_num [Fin.sum_univ_succ] at h ⊢
  linarith
theorem sortedBound (S : Finset Cube) (h : Antitone (coord S))
    (pos : ∀ i, 0 ≤ coord S i) :
    4*mass S ≤ (3*(S.card:ℝ)+16)^2 := by
  have e := bound (coord S 0) (coord S 1) (coord S 2) (coord S 3) (coord S 4) (coord S 5) (coord S 6) (coord S 7) S.card
    (sub_nonneg.mpr (h (by decide : (0 : Fin 8) ≤ 1)))
    (sub_nonneg.mpr (h (by decide : (1 : Fin 8) ≤ 2)))
    (sub_nonneg.mpr (h (by decide : (2 : Fin 8) ≤ 3)))
    (sub_nonneg.mpr (h (by decide : (3 : Fin 8) ≤ 4)))
    (sub_nonneg.mpr (h (by decide : (4 : Fin 8) ≤ 5)))
    (sub_nonneg.mpr (h (by decide : (5 : Fin 8) ≤ 6)))
    (sub_nonneg.mpr (h (by decide : (6 : Fin 8) ≤ 7)))
    (pos 7)
    (by linarith only [row8 S])
    (by linarith only [row9 S])
    (by linarith only [row10 S])
    (by linarith only [row11 S])
    (by linarith only [row12 S])
    (by linarith only [row13 S])
    (by linarith only [row14 S])
    (by linarith only [row15 S])
    (by linarith only [row16 S])
    (by linarith only [row17 S])
    (by linarith only [row18 S])
    (by linarith only [row19 S])
    (by linarith only [row20 S])
    (by linarith only [row21 S])
    (by linarith only [row22 S])
    (by linarith only [row23 S])
    (by linarith only [row24 S])
    (by linarith only [row25 S])
  unfold mass
  norm_num [Fin.sum_univ_succ]
  linarith only [e]
theorem massBound (S : Finset Cube) : 4*mass S ≤ (3*(S.card:ℝ)+16)^2 := by
  obtain ⟨T,c,v,h,l⟩ := reduce S
  rw [← v,← c]
  exact sortedBound T h l
end
end Eight
