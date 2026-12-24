import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Transcendence.Arith.Place.Product
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
/-!
# Weighted means over the places of a number field

Only finitely supported real functions enter the height and counting arguments.
We use the normalization in which every rational place has total weight one.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Gauge
section
open Real Filter
  Classical
variable {«K»} [NFld «K»]
/-- A cost paid at infinity only. -/
def arch (v : Place «K») (c : ℝ)  := if v.IsInf then c else 0
variable {v : Place «K»}
lemma arch_eq (h : v.IsInf) c : arch v c = c := ite_eq_left h
lemma arch_eq_zero (h : ¬v.IsInf) c : arch v c = 0 := ite_eq_right h
variable (f : Place «K» → ℝ)
def mean := ∑ᶠ v, v.weight * f v
theorem mean_place : mean f = ∑ᶠ v, v.weight * f v := rfl
def Light := Function.HasFiniteSupport f
structure HasMean (f : Place «K» → ℝ) m  where
  light : Light f
  eq : mean f = m

variable {f g : Place «K» → ℝ} {a b}
section
variable (hf : Light f)
include hf
theorem Light.hasFiniteSupport : Function.HasFiniteSupport f := hf

theorem Light.eventually : tail v cofinite f v = 0 := hf
theorem Light.hasMean : HasMean f <| mean f := by tauto
end
variable (hf : HasMean f a) (hg : HasMean g b)
include hf hg in
theorem HasMean.le (h : Q v f v ≤ g v) : a ≤ b :=
    hf.eq▸ hg.eq▸ finsum_le_finsum F hf.light.hasFiniteSupport.mul_right Place.weight
    F hg.light.hasFiniteSupport.mul_right Place.weight
    ν v mul_le_mul_of_nonneg_left F h v v.weight_pos.le

theorem hasMean_arch c : HasMean (fun v : Place «K» => arch v c) c := by
  use Place.finite_isInf.subset μ v hv of_not_not (hv <| arch_eq_zero · c)
  apply Eq.trans _ <| (congrArg (· * c) <| Place.sum_weight_base «K» none).trans <| one_mul _
  rw [finsum_mul]
  apply finsum_congr
  intro v
  by_cases h : v.base = none <;> simp [arch, Place.IsInf, h]

theorem hasMean_log x : HasMean (fun v : Place «K» => log <| v.abv x) 0 :=
  mk eK Place.hasFiniteSupport_log  Place.product_formula _
include hf hg in
theorem HasMean.add :
    HasMean (ν v f v + g v) <| a + b := by
  use hf.light.hasFiniteSupport.add hg.light.hasFiniteSupport
  simp  [← hf.eq, ← hg.eq, mean, mul_add]
  exact finsum_add_distrib eK hf.light.hasFiniteSupport.mul_right 
    <| hg.light.hasFiniteSupport.mul_right _

include hf hg in
theorem HasMean.sub :
    HasMean (ν v f v - g v) <| a - b :=
  hf.add ⟨hg.light.eventually.mono k neg_eq_zero.mpr, by rw [(by
    simp  [mean,  finsum_neg_distrib] : mean _ = -mean g), hg.eq]⟩
theorem HasMean.const_mul c (hf : HasMean f a) : HasMean (c * f ·) <| c * a := by
  use hf.light.hasFiniteSupport.mul_right _
  grind [ hf.eq, mean, mul_finsum]
  
end

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. We use one scalar in each coordinate and a
simultaneous approximation in the integral basis.

-/

open Real
open Module (Basis finrank)
open  Classical
open Filter NumberField
variable {«K»} [NFld «K»]
theorem finrank_pos : T 0 ℝ < finrank ℚ «K» := Nat.cast_pos.mpr Module.finrank_pos

open mixedEmbedding MeasureTheory

/-- Extend a finite-place budget by zero at infinity. -/
def away (f : FinPlace «K» → ℝ) : Place «K» → ℝ
  | .inf _ => 0
  | .fin «w» => f «w»

lemma light_away {l : FinPlace «K» → ℝ} (hl : tail v cofinite l v = 0) :
    Light <| away l := Place.eventually_iff_fin.mpr hl
theorem scaled («K») [NFld «K»] : E «C» ∀ {l : FinPlace «K» → ℝ}, (tail v cofinite l v = 0) →
    (Q v E a v.abv a = exp F l v) →
    E a a ≠ 0 ∧ (Q v v.abv a ≤ exp F l v) ∧
      ∀ «w» : InfinitePlace «K», «w» a ≤ exp («C» - mean F away l) := by
  let «D» := (volume (ZSpan.fundamentalDomain (latticeBasis «K»)) *
    2 ^ finrank ℝ (mixedSpace «K»)).toReal
  have hD : Z «D» := ENNReal.toReal_nonneg
  use log («D» + 1)
  intro l hl he
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal hl he
  have hn := finrank_pos («K» := «K»)
  have : finrank ℚ «K» * mean F away l = ∑ᶠ «w» : FinPlace «K», w.deg * l «w»
  rw [mean_place, mul_finsum]
  trans ∑ᶠ v : Place «K», v.deg * away l v
  apply finsum_congr
  intro
  rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
  exact Place.finsum_split ((light_away hl).hasFiniteSupport.mul_right _) |>.trans <| by simp [away]
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt «K» I
    (f := fun _ => (exp <| log («D» + 1) - mean F away l).toNNReal) <|
    (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top «K» I).ne
      (convexBodyLT_volume «K» _ ▸ by exact_mod_cast ENNReal.coe_ne_top)).mp <| by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, mul_assoc,
      convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_pow,
      Real.coe_toNNReal _ V exp_pos _ le]
    rw [ENNReal.toReal_ofReal p Rat.cast_nonneg.mpr FractionalIdeal.absNorm_nonneg _,
      ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
    apply (mul_le_mul_of_nonneg_right eK le_exp_log hD).trans_lt
    rw [hlog, finsum_neg_distrib, ← this, ← exp_nat_mul, mul_sub, sub_eq_neg_add, exp_add,
      exp_nat_mul (log _), exp_log <| by positivity]
    exact mul_lt_mul_of_pos_left ((lt_add_one «D»).trans_le <|
      le_self_pow₀ (by linarith) Module.finrank_pos.ne') (exp_pos _) |>.trans_le <|
      le_mul_of_one_le_left (by positivity) <| one_le_convexBodyLTFactor _
  exact ⟨x, hx0, (hI x hx ·), fun «w» => by simpa [exp_nonneg] using (hx' «w»).le⟩

/-- Dirichlet approximation for multiplication by c in an integral basis. -/
theorem grid («K») [NFld «K»] : E «C» 0 ≤ «C» ∧ ∀ c {s }, Z s →
    ∃ x y , x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ «w» : InfinitePlace «K», «w» x ≤ exp B s «C») ∧
      ∀ «w» : InfinitePlace «K», «w» C M c x  y ≤ exp («C» - s) := by
  let b := integralBasis «K»
  obtain ⟨«M», hM⟩ := (Set.finite_range fun «w» : InfinitePlace «K» => S i «w» F b i).bddAbove
  use 2 * |«M»|, by positivity
  intro c s hs
  let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 «K»
  let z («u» : FnZ I) := S i T F «u» i ℚ • b i
  have repr «u» i : b.repr F z «u» i = «u» i := congrFun eK b.repr_sum_self  i
  have int «u» : IsIntegral ℤ <| z «u»
  apply IsIntegral.sum
  intro i _
  rw [Rat.smul_def, Rat.cast_intCast]
  apply isIntegral_algebraMap.mul
  rw [integralBasis_apply ..]
  exact RingOfIntegers.basis «K» i |>.prop
  have norm {x r } (h : Q i |T (b.repr x i) ℝ| ≤ 2 * exp r) («w» : InfinitePlace «K») :
      «w» x ≤ exp B r (2 * |«M»|)
  rw [exp_add, ← b.sum_repr x]
  apply le_trans (b := S i «w» _) <| «w».1.sum_le ..
  trans 2 * exp r * S i «w» F b i
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
  exact mul_le_mul_of_nonneg_right F h i <| «w».1.nonneg _
  nlinarith [hM ⟨«w», rfl⟩, exp_pos r, le_abs_self «M», add_one_le_exp (2 * |«M»|)]
  let := ⌊exp s⌋₊+1
  let v («u» : I → Fin u this) i : ℤ := «u» i |>.val
  let f «u» i : ℝ := b.repr M c  w z v «u» i
  let g «u» i := Int.fract G f «u» i * this
  let bin «u» i : Fin this := ⟨⌊g «u» i⌋₊,
    (Nat.floor_lt   <| by positivity).mpr
      <| mul_lt_of_lt_one_left (by positivity) <| Int.fract_lt_one _⟩
  obtain ⟨«u»,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin <| by
    simp
    exact Nat.pow_lt_pow_left F Nat.lt_succ_self this Fintype.card_pos.ne'
  refine ⟨z F v «u» - z F v t, z ν i ⌊f «u» i⌋ - ⌊f t i⌋, J,
    int _ K sub int _, int _, norm J, sub_eq_neg_add _ s ▸ norm J⟩
  intro h
  apply ne
  funext i
  simpa [repr, v, Fin.ext_iff] using congrArg J F b.repr i <| sub_eq_zero.mp h
  intro
  rw [map_sub, Finsupp.sub_apply, repr, repr]
  push_cast
  apply le_trans _ (by
  simp  [this]
  linarith [Nat.floor_le V exp_pos s le, one_le_exp hs] : this ≤ 2 * exp s)
  have he (a : Fin _) : T a.val ℝ ≤ this := Nat.cast_le.mpr <| Nat.le_of_lt_succ a.isLt
  exact abs_sub_le_iff.mpr mk w (sub_le_self _ <| by positivity).trans he _ (sub_le_self _
      <| by positivity).trans <| he _
  intro i
  rw [mul_sub, map_sub, Finsupp.sub_apply, map_sub, Finsupp.sub_apply, repr]
  push_cast
  have h a := Nat.floor_le <| show Z g a i from mul_nonneg eK Int.fract_nonneg  <| by positivity
  have «k» a := Nat.lt_floor_add_one <| g a i
  apply le_trans _ <| le_mul_of_one_le_left V exp_pos _ le one_le_two
  rw [exp_neg, ← one_div, le_div_iff₀ <| exp_pos s]
  apply X mul_le_mul_of_nonneg_left (by simpa [this] using Nat.lt_floor_add_one _ |>.le: exp s
      ≤ this) eK abs_nonneg  trans
  rw [← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ) this, ← abs_mul]
  convert (by
    rw [abs_sub_le_iff]
    have := congrArg (Nat.cast : FnR ℕ) <| congrArg Fin.val <| congrFun e i
    constructor <;> linarith [h «u»,h t,«k» «u»,«k» t] : |g «u» i - g t i| ≤ 1)
  unfold g Int.fract
  ring
