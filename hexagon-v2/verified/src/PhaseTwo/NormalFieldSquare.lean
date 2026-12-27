import PhaseTwo.NormalFieldProjection

/-! # A square rational function over a perfect ground field is coefficientwise square -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable [IsDomain B] [IsDomain U] [CharP K 2] [CharP L 2]

theorem square_part (h : ∀ k : K, ∃ t : K, t^2 = k)
    {x y z : U} (hy : y ≠ 0) (he : x * y^2 = z^2) (u : L →ₗ[K] K) :
    ∃ t : Norm B, t^2 = toNorm K B (hb.part u x) := by
  let D := FractionRing B
  let := charP_of_injective_algebraMap (algebraMap K D).injective 2
  let := charP_of_injective_algebraMap (algebraMap L U).injective 2
  let i := IsScalarTower.toAlgHom K B D
  have hi : Function.Injective i := IsFractionRing.injective B D
  have hr (t : D) : ∃ a b : B, b ≠ 0 ∧ t * i b = i a := by
    obtain ⟨⟨a,b⟩,ht⟩ := IsLocalization.surj (nonZeroDivisors B) t
    exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp b.property,ht⟩
  have hd := Scalar.Extends.original K L D
  have hj := induced_apply hb hd i
  have hinj := induced_injective hb hd hi hj
  let := target_domain hb hd hi hj hr
  obtain ⟨q,hq,hm,hq'⟩ := square_projection K D h
  let p := q.comp i.toLinearMap
  have hp (a b : B) : p (a * b^2) = p a * i (b^2) := by
    change q (i (a * b^2)) = q (i a) * i (b^2)
    rw [map_mul,map_pow,hm]
  have h₁ : p 1 = 1 := by
    change q (i 1) = 1
    rw [map_one]
    simpa only [one_pow] using hq 1
  have hfix := change_fixed hb hd p hp h₁ hj hinj hy he
  have hp' : p (hb.part u x) = i (hb.part u x) := by
    rw [← change_part hb hd p,hfix,hb.part_natural hd _ _ hj]
  obtain ⟨t,ht⟩ := hq' (i (hb.part u x))
  have ht' : t^2 = algebraMap B D (hb.part u x) := ht.trans hp'
  have hint : IsIntegral B t := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [ht']
    exact isIntegral_algebraMap
  exact ⟨⟨t,hint⟩,Subtype.ext ht'⟩

theorem norm_square_part (h : ∀ k : K, ∃ t : K, t^2 = k)
    {x : U} {z : Norm U} (hz : toNorm L U x = z^2) (u : L →ₗ[K] K) :
    ∃ t : Norm B, t^2 = toNorm K B (hb.part u x) := by
  obtain ⟨a,b,hb',he⟩ := norm_fractions (K := L) z
  apply square_part hb h hb' (z := a) _ u
  apply toNorm_injective (K := L)
  rw [map_mul,map_pow,map_pow,hz,← mul_pow,he]


theorem comparison_perfect (h : ∀ k : K, ∃ t : K, t^2 = k)
    (hl : ∀ c : L, ∃ t : L, t^2 = c)
    (hs : Local.Squares (toNorm L U).toRingHom) :
    Scalar.Extends K L (normMap hb) := by
  let := charP_of_injective_algebraMap (algebraMap L (Norm U)).injective 2
  refine Scalar.Extends.recognize (normMap_scalar hb) ?_
    (fun _ _ hz _ hk => norm_independent hb _ _ hz hk)
  intro z
  obtain ⟨x,hx⟩ := hs z
  change toNorm L U x = z^2 at hx
  choose root hr using hl
  choose v hv using norm_square_part hb h hx
  obtain ⟨s,hsum⟩ := hb.expand x
  have he : ∑ k ∈ s, root (Scalar.basis K L k) • normMap hb (v ((Scalar.basis K L).coord k)) = z := by
    apply frobenius_inj _ 2
    rw [map_sum,frobenius_def,← hx,← hsum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [frobenius_def,smul_pow,hr,← map_pow,hv,normMap_apply,map_smul]
  rw [← he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

end PhaseTwo.NormalField
