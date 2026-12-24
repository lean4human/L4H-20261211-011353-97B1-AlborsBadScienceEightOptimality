import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
namespace Eight
theorem bound (a b c d e f g h m : ℝ)
    (h0 : 0 ≤ a - b)
    (h1 : 0 ≤ b - c)
    (h2 : 0 ≤ c - d)
    (h3 : 0 ≤ d - e)
    (h4 : 0 ≤ e - f)
    (h5 : 0 ≤ f - g)
    (h6 : 0 ≤ g - h)
    (h7 : 0 ≤ h)
    (h8 : 0 ≤ - a + m)
    (h9 : 0 ≤ - a - b - c - d + 2 * m + 32)
    (h10 : 0 ≤ - a - b - c - d - e + 3 * m + 16)
    (h11 : 0 ≤ - a - b - c - d - e - f + 2 * m + 64)
    (h12 : 0 ≤ - a - b - c - d - e - f + 4 * m + 8)
    (h13 : 0 ≤ - a - b - c - d - e - f - g + 3 * m + 36)
    (h14 : 0 ≤ - a - b - c - d - e - f - g + 5 * m + 4)
    (h15 : 0 ≤ - a - b - c - d - e - f - g - h + 2 * m + 94)
    (h16 : 0 ≤ - a - b - c - d - e - f - g - h + 4 * m + 20)
    (h17 : 0 ≤ -2 * a - 2 * b - c - d - e - f - g - h + 4 * m + 64)
    (h18 : 0 ≤ -2 * a - 2 * b - c - d - e - f - g - h + 6 * m + 16)
    (h19 : 0 ≤ -2 * a - 2 * b - 2 * c - d - e - f - g + 408)
    (h20 : 0 ≤ -2 * a - 2 * b - 2 * c - d - e - f - g + 6 * m + 24)
    (h21 : 0 ≤ -5 * a - 5 * b - 5 * c - 2 * d - 2 * e - 2 * f - 2 * g - 2 * h + 13 * m + 98)
    (h22 : 0 ≤ -4 * a - 4 * b - 4 * c - d - e - f - g - h + 9 * m + 98)
    (h23 : 0 ≤ -5 * a - 5 * b - 5 * c - 3 * d - 2 * e - 2 * f - g - h + 14 * m + 74)
    (h24 : 0 ≤ -5 * a - 5 * b - 5 * c - 4 * d - 3 * e - 3 * f - 2 * g - 2 * h + 15 * m + 96)
    (h25 : 0 ≤ -5 * a - 5 * b - 5 * c - 2 * d - e - f - g - h + 13 * m + 76)
    : 0 ≤ (3*m+16)^2 - 4*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2) := by
  let t0 : ℝ := a - b
  change 0 ≤ t0 at h0
  let t1 : ℝ := b - c
  change 0 ≤ t1 at h1
  let t2 : ℝ := c - d
  change 0 ≤ t2 at h2
  let t3 : ℝ := d - e
  change 0 ≤ t3 at h3
  let t4 : ℝ := e - f
  change 0 ≤ t4 at h4
  let t5 : ℝ := f - g
  change 0 ≤ t5 at h5
  let t6 : ℝ := g - h
  change 0 ≤ t6 at h6
  let t7 : ℝ := h
  change 0 ≤ t7 at h7
  let t8 : ℝ := - a + m
  change 0 ≤ t8 at h8
  let t9 : ℝ := - a - b - c - d + 2 * m + 32
  change 0 ≤ t9 at h9
  let t10 : ℝ := - a - b - c - d - e + 3 * m + 16
  change 0 ≤ t10 at h10
  let t11 : ℝ := - a - b - c - d - e - f + 2 * m + 64
  change 0 ≤ t11 at h11
  let t12 : ℝ := - a - b - c - d - e - f + 4 * m + 8
  change 0 ≤ t12 at h12
  let t13 : ℝ := - a - b - c - d - e - f - g + 3 * m + 36
  change 0 ≤ t13 at h13
  let t14 : ℝ := - a - b - c - d - e - f - g + 5 * m + 4
  change 0 ≤ t14 at h14
  let t15 : ℝ := - a - b - c - d - e - f - g - h + 2 * m + 94
  change 0 ≤ t15 at h15
  let t16 : ℝ := - a - b - c - d - e - f - g - h + 4 * m + 20
  change 0 ≤ t16 at h16
  let t17 : ℝ := -2 * a - 2 * b - c - d - e - f - g - h + 4 * m + 64
  change 0 ≤ t17 at h17
  let t18 : ℝ := -2 * a - 2 * b - c - d - e - f - g - h + 6 * m + 16
  change 0 ≤ t18 at h18
  let t19 : ℝ := -2 * a - 2 * b - 2 * c - d - e - f - g + 408
  change 0 ≤ t19 at h19
  let t20 : ℝ := -2 * a - 2 * b - 2 * c - d - e - f - g + 6 * m + 24
  change 0 ≤ t20 at h20
  let t21 : ℝ := -5 * a - 5 * b - 5 * c - 2 * d - 2 * e - 2 * f - 2 * g - 2 * h + 13 * m + 98
  change 0 ≤ t21 at h21
  let t22 : ℝ := -4 * a - 4 * b - 4 * c - d - e - f - g - h + 9 * m + 98
  change 0 ≤ t22 at h22
  let t23 : ℝ := -5 * a - 5 * b - 5 * c - 3 * d - 2 * e - 2 * f - g - h + 14 * m + 74
  change 0 ≤ t23 at h23
  let t24 : ℝ := -5 * a - 5 * b - 5 * c - 4 * d - 3 * e - 3 * f - 2 * g - 2 * h + 15 * m + 96
  change 0 ≤ t24 at h24
  let t25 : ℝ := -5 * a - 5 * b - 5 * c - 2 * d - e - f - g - h + 13 * m + 76
  change 0 ≤ t25 at h25
  have s0 : 0 ≤ 259415972592 * (t0 * t1) + 249796702344 * (t0 * t2) + 196855047480 * (t0 * t3) + 353171694288 * (t0 * t8) + 4210684044 * (t0 * t12) + 43008906050 * (t0 * t13) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h1)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h2)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h3)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h8)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h12)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h13)
  have s6 : 0 ≤ 1007330410 * (t0 * t14) + 17539359448 * (t0 * t15) + 47026163000 * (t0 * t16) + 8516512536 * (t0 * t24) + 115730939100 * (t1 * t2) + 82960402560 * (t1 * t3) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h14)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h15)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h16)
    exact mul_nonneg (by norm_num) (mul_nonneg h0 h24)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h2)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h3)
  have s12 : 0 ≤ 81766380360 * (t1 * t7) + 548070284160 * (t1 * t8) + 81604045320 * (t1 * t17) + 6699918960 * (t1 * t18) + 6266092560 * (t1 * t20) + 14676527040 * (t1 * t23) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h7)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h8)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h17)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h18)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h20)
    exact mul_nonneg (by norm_num) (mul_nonneg h1 h23)
  have s18 : 0 ≤ 418552561980 * (t2 * t8) + 45134039160 * (t2 * t22) + 48903080940 * (t2 * t25) + 285402588030 * (t3 * t4) + 304858207920 * (t3 * t5) + 53480299320 * (t3 * t6) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h2 h8)
    exact mul_nonneg (by norm_num) (mul_nonneg h2 h22)
    exact mul_nonneg (by norm_num) (mul_nonneg h2 h25)
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h4)
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h5)
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h6)
  have s24 : 0 ≤ 332305424640 * (t3 * t8) + 97573155120 * (t3 * t9) + 411930761760 * (t3 * t10) + 265160235130 * (t4 * t5) + 10777866120 * (t4 * t8) + 361132919280 * (t4 * t10) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h8)
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h9)
    exact mul_nonneg (by norm_num) (mul_nonneg h3 h10)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h5)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h8)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h10)
  have s30 : 0 ≤ 23029922580 * (t4 * t14) + 15467121180 * (t4 * t18) + 2197913480 * (t4 * t19) + 23309466250 * (t4 * t20) + 39943355760 * (t4 * t25) + 429497465600 * (t5 * t10) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h14)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h18)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h19)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h20)
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h25)
    exact mul_nonneg (by norm_num) (mul_nonneg h5 h10)
  have s36 : 0 ≤ 11895006760 * (t5 * t11) + 68413956800 * (t5 * t12) + 22040247040 * (t5 * t23) + 17650203760 * (t5 * t24) + 65123290260 * (t6 * t12) + 115251231060 * (t6 * t13) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h5 h11)
    exact mul_nonneg (by norm_num) (mul_nonneg h5 h12)
    exact mul_nonneg (by norm_num) (mul_nonneg h5 h23)
    exact mul_nonneg (by norm_num) (mul_nonneg h5 h24)
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h12)
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h13)
  have s42 : 0 ≤ 17111302740 * (t6 * t14) + 1158736320 * (t6 * t18) + 206189991000 * (t6 * t20) + 28090959120 * (t6 * t24) + 59214154860 * (t7 * t16) + 134366182020 * (t7 * t18) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h14)
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h18)
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h20)
    exact mul_nonneg (by norm_num) (mul_nonneg h6 h24)
    exact mul_nonneg (by norm_num) (mul_nonneg h7 h16)
    exact mul_nonneg (by norm_num) (mul_nonneg h7 h18)
  have s48 : 0 ≤ 9872349480 * (t7 * t21) + 91284071760 * (t7 * t24) + 7834065120 * (t8 * t15) + 134148918960 * (t8 * t16) + 7305076800 * (t9 * t13) + 20706114240 * (t9 * t16) := by
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    apply add_nonneg
    exact mul_nonneg (by norm_num) (mul_nonneg h7 h21)
    exact mul_nonneg (by norm_num) (mul_nonneg h7 h24)
    exact mul_nonneg (by norm_num) (mul_nonneg h8 h15)
    exact mul_nonneg (by norm_num) (mul_nonneg h8 h16)
    exact mul_nonneg (by norm_num) (mul_nonneg h9 h13)
    exact mul_nonneg (by norm_num) (mul_nonneg h9 h16)
  have sum := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg s0 s6) s12) s18) s24) s30) s36) s42) s48)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 84638131200)
  convert sum using 1
  ring
end Eight
