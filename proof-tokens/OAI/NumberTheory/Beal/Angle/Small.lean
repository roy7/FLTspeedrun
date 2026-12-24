import OAI.NumberTheory.Beal.Angle
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone
variable {η : ℝ}
theorem exists_angle : OVal η → η ≤ 1/10 → ∃ g : Angle, g.η = η := by
  intro he he'
  obtain ⟨d, hd⟩ := @exists_eq ℝ <| η^2/100
  have h0 : OVal d := by rw [hd]; positivity
  have : d ≤ η/900 := by nlinarith
  let r : Sector := receipt C J C η 8 d B J C η 8 d by linarith
  obtain ⟨«R», _⟩ := @exists_eq ℝ <| B 1 J C η 2*d
  have : d < «R» := by linarith [mul_pos he h0]
  have : «R» ≤ 2*d := by nlinarith
  obtain ⟨«u», ⟨hl, hu⟩, hm⟩ := r.mass_mvt
  simp only [r] at hl hu
  have ht : √(1+«u»^2)^3 ≤ 1+η/4 := pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith⟩ : _ ≤ 1+η/36) 3 K trans by nlinarith
  have ht' := one_le_pow₀ (n := 3) <| Real.one_le_sqrt.mpr <|
    le_add_of_nonneg_right <| sq_nonneg «u»
  have : r.mass * √(1+«u»^2)^3 = d := by rw [hm]; simp only [r]; field_simp; ring
  have hp := r.mass_pos
  have hle := le_mul_of_one_le_right hp.le ht' |>.trans_eq this
  have := mul_nonneg hp.le <| sub_nonneg.mpr he'
  have hW : «R» ≤ B 1 η*r.mass := by nlinarith [mul_nonneg this he.le]
  obtain ⟨m, ⟨_⟩, hm⟩ := intermediate_value_Ioo (by linarith : Z «R»)
    (by fun_prop (disch := intro; positivity) : Continuous ν x x / √(1+x^2)).continuousOn
    ⟨(by simpa : _ < r.mass), by
      rw [lt_div_iff₀ <| by positivity]
      linarith [mul_pos he h0, mul_le_mul hle (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩ :
        √(1+«R»^2) ≤ 1+η/4) (by positivity) <| by positivity]⟩
  refine ⟨.«mk» η he he' r.mass (by linarith) (receipt (-1) 1 by norm_num)
    (receipt (-(η/8)-d) (-(η/8)+d) by linarith) r (receipt (-m) m by linarith)
    (receipt (-«R») «R» by linarith) J J J J le_rfl le_rfl J J J rfl J (by
      apply le_trans _ hW
      have := div_le_self (by linarith : Z «R») <|
        Real.one_le_sqrt.mpr <|
        le_add_of_nonneg_right <| sq_nonneg «R»
      simp [Sector.mass_eq, neg_div]
      linarith) J J (by
      rintro x y z r₁ r₂ _ ⟨⟩ ⟨⟩ ⟨⟩ hr rfl hv
      simp only [r] at *
      have h : OVal y-x := by linarith
      have : 2*B d «R» ≤ η*(y-x) := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : η/6 ≤ y-x) he.le]
      have := mul_nonneg hr (by linarith : Z η*(y-x) - (x+y-2*z))
      have := mul_nonneg hr (by linarith : Z η*(y-x) + (x+y-2*z))
      constructor <;> constructor <;> apply le_of_mul_le_mul_right _ h <;> linarith), rfl⟩
  all_goals grind [Sector.le_iff, Sector.mass_eq]
