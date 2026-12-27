import PhaseTwo.IsotypicChange
import PhaseTwo.GaloisProjectionBase
import PhaseTwo.GroundSequenceSection

/-! # Equivariant retractions descend through arbitrary field extensions -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K E A B M N M' N' : Type} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module E M'] [AddCommGroup N'] [Module E N']
    {G : AffineGroup K A} {H : AffineGroup E B}
    {V : G.Representation M} {W : G.Representation N}
    {V' : H.Representation M'} {W' : H.Representation N'}
    {j : H.Isomorphism (G.extendField E)}
    (p : Change j V V') (q : Change j W W')

open GaloisProjection

theorem slice_commutes (φ : E →ₗ[K] K) (g : M →ₗ[K] N) (z : E ⊗[K] M) :
    g (CharTwo.slice φ z) = CharTwo.slice φ (g.baseChange E z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [CharTwo.slice_tmul,LinearMap.baseChange_tmul,CharTwo.slice_tmul,map_smul]

def extract (r : N' →ₗ[E] M') : N →ₗ[K] M :=
  (CharTwo.slice (coefficient K E)).comp
    (((p.e.symm.toLinearMap.comp (r.comp q.e.toLinearMap)).restrictScalars K).comp
      (TensorProduct.mk K E N 1))

theorem extract_apply (r : N' →ₗ[E] M') (x : N) :
    extract p q r x = CharTwo.slice (coefficient K E) (p.e.symm (r (q.e ((1:E) ⊗ₜ[K] x)))) := rfl

theorem extract_test (r : N' →ₗ[E] M') (hr : W'.TestMap V' r) : W.TestMap V (extract p q r) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [extract_apply,extract_apply,slice_commutes]
  congr 1
  apply p.e.injective
  rw [p.e.apply_symm_apply,← p.action,p.e.apply_symm_apply,← q.lifts]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hr) _ _

theorem extract_left {i : M →ₗ[K] N} {i' : M' →ₗ[E] N'}
    (hi : ∀ x, q.e ((1:E) ⊗ₜ[K] i x) = i' (p.e ((1:E) ⊗ₜ[K] x)))
    (r : N' →ₗ[E] M') (hr : r.comp i' = LinearMap.id) : (extract p q r).comp i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have h (y : M') : r (i' y) = y := LinearMap.congr_fun hr _
  rw [LinearMap.comp_apply,extract_apply,hi,h,p.e.symm_apply_apply,CharTwo.slice_tmul,
    coefficient_one,one_smul,LinearMap.id_apply]

variable {D D' : Type} [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module E D']
    {Z : G.Representation D} {Z' : H.Representation D'}
    {i : M →ₗ[K] N} {i' : M' →ₗ[E] N'} {f : N →ₗ[K] D} {f' : N' →ₗ[E] D'}

theorem split_exact (h : UniversalExact V W Z i f) (s : SplitExact V' W' Z' i' f')
    (hi : ∀ x, q.e ((1:E) ⊗ₜ[K] i x) = i' (p.e ((1:E) ⊗ₜ[K] x))) :
    Nonempty (SplitExact V W Z i f) :=
  split_of_retract h _ (extract_test p q s.retract s.retract_test)
    (extract_left p q hi _ s.left)
end
end PhaseTwo.LayerSplit
