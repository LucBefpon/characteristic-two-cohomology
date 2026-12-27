import TargetBridgeTensor
import TargetBridgePoint

/-! Compare the preimage of the global diagonal with the residue kernel
at every point of a chart intersection. Both directions concern the full
tensor prime, not just its contractions. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K Y D : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace D]
    {P : LRS K Y} {M : LRS K D} {U V : Opens Y} {y : Y}
    {R B : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]

structure IsDiagonal (b : Binary P P M) (δ : Hom P M) : Prop where
  left : b.fst.comp δ = Hom.ident P
  right : b.snd.comp δ = Hom.ident P

/-- Only the closed image of the global diagonal is used. -/
def Separated (P : LRS K Y) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (M : LRS K D) (b : Binary P P M) (δ : Hom P M),
    IsDiagonal b δ ∧ IsClosed (Set.range δ.pt)

theorem Chart.pull_diag (c : Chart P R U) (f : Hom M P) (δ : Hom P M)
    (he : f.comp δ = Hom.ident P) (m : f.pt (δ.pt y) ∈ U) (h : y ∈ U) :
    (δ.map y).comp (c.pullAt f m) = c.eval ⟨y,h⟩ :=
  AlgHom.ext fun r => Hom.of_eq he y m h (c.coord r)

namespace IsDiagonal
variable {b : Binary P P M} {δ : Hom P M} (hd : IsDiagonal b δ)
    (c : Chart P R U) (d : Chart P B V)

include hd

theorem kernel {q : PrimeSpectrum (R ⊗[K] B)} (h : (b.rectangle c d).pt q = δ.pt y) :
    ∃ (m : y ∈ U) (n : y ∈ V), ∀ a : R ⊗[K] B, a ∈ q.asIdeal ↔
      ¬ IsUnit (productMap (c.eval ⟨y,m⟩) (d.eval ⟨y,n⟩) a) := by
  have eq := b.tensor_kernel c d q
  rw [h] at eq
  obtain ⟨l,r,e⟩ := eq
  have hl : b.fst.pt (δ.pt y) = y := congrArg (fun f => Hom.pt f y) hd.left
  have hr : b.snd.pt (δ.pt y) = y := congrArg (fun f => Hom.pt f y) hd.right
  have m : y ∈ U := hl ▸ l
  have n : y ∈ V := hr ▸ r
  have comm : (δ.map y).comp (productMap (c.pullAt b.fst l) (d.pullAt b.snd r)) =
      productMap (c.eval ⟨y,m⟩) (d.eval ⟨y,n⟩) := by
    rw [comp_productMap, c.pull_diag b.fst δ hd.left l m, d.pull_diag b.snd δ hd.right r n]
  refine ⟨m,n,fun a => ?_⟩
  rw [← comm, AlgHom.comp_apply, δ.unit, e]

theorem through_residue (m : y ∈ U) (n : y ∈ V) :
    (b.rectangle c d).pt
      (comap ((residue P y).comp (productMap (c.eval ⟨y,m⟩) (d.eval ⟨y,n⟩))).toRingHom ⊥)
      = δ.pt y := by
  let u := (residue P y).comp (c.eval ⟨y,m⟩)
  let v := (residue P y).comp (d.eval ⟨y,n⟩)
  have e : b.pair (c.fromSpec u) (d.fromSpec v) = δ.comp (canonicalPoint P y) := by
    apply b.ext
    · exact (b.left _ _).trans ((c.residue_point m).trans
        (congrArg (fun f => Hom.comp f (canonicalPoint P y)) hd.left).symm)
    · exact (b.right _ _).trans ((d.residue_point n).trans
        (congrArg (fun f => Hom.comp f (canonicalPoint P y)) hd.right).symm)
  rw [comp_productMap]
  exact congrArg (fun f => Hom.pt f ⊥) ((b.specialize c d u v).trans e)

#print axioms kernel
#print axioms through_residue

end IsDiagonal
end
end TargetBridge
