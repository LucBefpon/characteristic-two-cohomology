import PhaseTwo.NormalSplitFull
import PhaseTwo.IsotypicGrouped

/-! # Equivariant morphisms of split costandard modules of equal height -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} {hb : Scalar.Extends K L f}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open NormalSplit

open CharTwo.Symbol
variable {a b : F.P}
    {V : G.Representation (induced d a)} {W : G.Representation (induced d b)}
    (hv : V.TestMap G.leftRegular.rep (induced d a).subtype)
    (hw : W.TestMap G.leftRegular.rep (induced d b).subtype)

def geometric (red : G.Reductive) (T : induced d a →ₗ[K] induced d b) :
    d.nabla a →ₗ[L] d.nabla b :=
  (sections d b).comp ((T.baseChange L).comp (sections_equiv hs red d a).symm.toLinearMap)

include hv hw hs in
theorem geometric_act (red : G.Reductive) (T : induced d a →ₗ[K] induced d b)
    (ht : V.Intertwines W T) (g : (G.extendField L).Point L) (x : d.nabla a) :
    geometric hs red T (inducedAct d.weights a g x) =
      inducedAct d.weights b g (geometric hs red T x) := by
  obtain ⟨y,rfl⟩ := sections_onto hs red d a x
  rw [← sections_act hv,geometric,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.comp_apply]
  have he (x) : (sections_equiv hs red d a).symm.toLinearMap (sections d a x) = x :=
    (sections_equiv hs red d a).symm_apply_apply x
  rw [he,he,← (Representation.intertwines_test _ _ _).mp ht,sections_act hw]

include hv hw hs in
theorem zero (red : G.Reductive) (hh : d.height a = d.height b) (hne : a ≠ b)
    (T : induced d a →ₗ[K] induced d b) (ht : V.Intertwines W T) : T = 0 := by
  have hz := InducedHom.geometric_zero (d.orderSectionData (red.extendField L)) hh.le hne _
    (geometric_act hs hv hw red T ht)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hz ((sections_equiv hs red d a) ((1:L) ⊗ₜ[K] x))
  change sections d b (T.baseChange L ((sections_equiv hs red d a).symm _)) = 0 at he
  rw [LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul] at he
  have he' := (sections_equiv hs red d b).injective (he.trans (map_zero _).symm)
  have hv' := congrArg (CharTwo.slice u) he'
  rwa [CharTwo.slice_tmul,hu,one_smul,map_zero] at hv'

include hv hs in
theorem scalar (red : G.Reductive) (T : Module.End K (induced d a))
    (ht : V.Intertwines V T) : ∃ c : K, T = c • LinearMap.id := by
  obtain ⟨t,he⟩ := InducedHom.geometric_scalar (d.orderSectionData (red.extendField L)) _
    (geometric_act hs hv hv red T ht)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  refine ⟨u t,LinearMap.ext fun x => ?_⟩
  let e := sections_equiv hs red d a
  have h := LinearMap.congr_fun he (e ((1:L) ⊗ₜ[K] x))
  change e (T.baseChange L (e.symm (e _))) = t • e ((1:L) ⊗ₜ[K] x) at h
  rw [LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h
  have h' := congrArg (CharTwo.slice u) (e.injective h)
  rwa [CharTwo.slice_tmul,hu,one_smul,CharTwo.slice_tmul] at h'

include hs in
theorem nontrivial (red : G.Reductive) (i : d.Λ) : Nontrivial (induced d i.val) := by
  let p := d.orderSectionData (red.extendField L)
  obtain ⟨x,hx⟩ := sections_onto hs red d i.val (p.normalized i).f
  by_contra! h
  have hz : x = 0 := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul c y => rw [Subsingleton.elim y 0,TensorProduct.tmul_zero]
    | add y w hy hw => rw [hy,hw,add_zero]
  rw [hz,map_zero] at hx
  have he := (p.normalized i).norm
  rw [← hx] at he
  exact zero_ne_one he

end PhaseTwo.NormalOrbit
