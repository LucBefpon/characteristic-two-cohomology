import PhaseTwo.ManuscriptEarlySpecialByComul

/-! # The group represented by the scalar invariants -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

def delta (h : p ∣ n+1) : fixed K n p →ₐ[K] fixed K n p ⊗[K] fixed K n p :=
  let f := Algebra.TensorProduct.map (fixed K n p).val (fixed K n p).val
  let hf := PGL2.tensor_injective (f := (fixed K n p).val) (g := (fixed K n p).val)
    Subtype.val_injective Subtype.val_injective
  (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp
    (((group K n).Δ.comp (fixed K n p).val).codRestrict f.range (delta_mem K h))

theorem delta_spec (a : fixed K n p) :
    (group K n).Δ ((fixed K n p).val a) =
      Algebra.TensorProduct.map (fixed K n p).val (fixed K n p).val (delta K h a) := by
  let f := Algebra.TensorProduct.map (fixed K n p).val (fixed K n p).val
  let e := AlgEquiv.ofInjective f (PGL2.tensor_injective
    (f := (fixed K n p).val) (g := (fixed K n p).val) Subtype.val_injective Subtype.val_injective)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨(group K n).Δ a.val,delta_mem K h a⟩).symm

def quotientGroup (h : p ∣ n+1) : AffineGroup K (fixed K n p) :=
  PGL2.hopfSub (group K n) (fixed K n p).val Subtype.val_injective (delta K h)
    (((group K n).σ.comp (fixed K n p).val).codRestrict _ fun a => inv K h a.property)
    (delta_spec K h) (fun _ => rfl)

def projection : (group K n).Hom (quotientGroup K h) :=
  Hom.ofComul (fixed K n p).val (delta_spec K h)

theorem proj_ker (g : (group K n).Point R) : (projection K h).point g = 1 ↔
    ∀ a ∈ fixed K n p, g.eval a = (1 : (group K n).Point R).eval a := by
  rw [← map_one (projection K h).point]
  exact ⟨fun e a ha => congrArg (fun z => Point.eval z (⟨a,ha⟩ : fixed K n p)) e,
    fun e => Point.ext (AlgHom.ext fun a => e _ a.property)⟩

end ByScalars

end
end PhaseTwo.Manuscript.Special
