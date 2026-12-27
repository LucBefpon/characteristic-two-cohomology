import CharTwo.GeoTransport
import CharTwo.SymbolPairLattices

/-!
# A semilinear action on a group and on its closed subgroups

Keeping the two actions on functions and points together makes it possible
to transport root spaces as well as torus normalizers.
-/

noncomputable section
namespace PhaseTwo.HeightConjugate

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L B A : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra L B] [CommRing A] [Algebra K A]
    {σ : L ≃ₐ[K] L} {G : AffineGroup K A} {Y : AffineGroup L B} {r : ℕ}


/-- An automorphism of the points and of the coefficients, with their common
scalar action. -/
structure Move (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) where
  coeff : B ≃+* B
  scalar : ∀ c, coeff (algebraMap L B c) = algebraMap L B (σ c)
  points : Y.Point L ≃* Y.Point L
  eval : ∀ g a, (points g).eval (coeff a) = σ (g.eval a)

namespace Move
variable (u : Move σ Y)

def symm : Move σ.symm Y where
  coeff := u.coeff.symm
  scalar c := by
    apply u.coeff.injective
    rw [RingEquiv.apply_symm_apply,u.scalar,AlgEquiv.apply_symm_apply]
  points := u.points.symm
  eval g a := by
    apply σ.injective
    rw [← u.eval,MulEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

theorem closed {T : Set (Y.Point L)} (h : Y.Closed T) : Y.Closed (u.points ⁻¹' T) := by
  intro x hx
  obtain ⟨f,⟨n,a,c,hf⟩,hn,hz⟩ := h _ hx
  refine ⟨fun y => σ.symm (f (u.points y)),⟨n,u.coeff.symm ∘ a,σ.symm ∘ c,?_⟩,?_,?_⟩
  · intro y
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply,hf,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Function.comp_apply,Function.comp_apply,AlgEquiv.apply_symm_apply,
      ← u.eval y,RingEquiv.apply_symm_apply]
  · exact (map_ne_zero_iff _ σ.symm.injective).mpr hn
  intro y hy
  exact (congrArg σ.symm (hz _ hy)).trans (map_zero σ.symm)

def homeo : PGL2.PointIso Y Y :=
  ⟨u.points,fun h => u.closed h,fun h => u.symm.closed h⟩

theorem mem_sub (M : Subgroup (Y.Point L)) (x : Y.Point L) :
    u.points x ∈ u.homeo.sub M ↔ x ∈ M := by
  change u.homeo.e x ∈ (u.homeo.sub M : Set _) ↔ _
  rw [u.homeo.pre,Set.mem_preimage,MulEquiv.symm_apply_apply]
  rfl

end Move

theorem transfer_inverse (G : AffineGroup K A) (σ : L ≃ₐ[K] L)
    (x : (G.extendField L).Point L) :
    transfer G σ.symm.toAlgHom (transfer G σ.toAlgHom x) = x := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [transfer_eval,transfer_eval]
  exact σ.symm_apply_apply _

def action (G : AffineGroup K A) (σ : L ≃ₐ[K] L) : Move σ (G.extendField L) where
  coeff := (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[K] A)).toRingEquiv
  scalar _ := rfl
  points :=
    { toFun := transfer G σ.toAlgHom
      invFun := transfer G σ.symm.toAlgHom
      left_inv := transfer_inverse G σ
      right_inv := transfer_inverse G σ.symm
      map_mul' := map_mul (transfer G σ.toAlgHom) }
  eval x z := by
    change (transfer G σ.toAlgHom x).eval
      ((Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[K] A)) z) = _
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul c a =>
      change (transfer G σ.toAlgHom x).eval (σ c ⊗ₜ[K] a) = σ (x.eval (c ⊗ₜ[K] a))
      conv_rhs => rw [← Scalar.smul_one,map_smul,smul_eq_mul,map_mul]
      rw [← Scalar.smul_one,map_smul,smul_eq_mul,transfer_eval]
      rfl

end PhaseTwo.HeightConjugate
end
