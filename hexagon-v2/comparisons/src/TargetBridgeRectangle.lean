import TargetBridgeRead
import TargetBridgeProduct
import TargetBridgePoint

/-! Identify the product rectangle as the open subfunctor where the
two projections land in the given affine opens. The test is on arbitrary
algebras and also gives the exact underlying set of the product open. -/
namespace TargetBridge.Binary
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 790000

variable {K R B S Y Z D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
    {P : LRS K Y} {Q : LRS K Z} {M : LRS K D} {U : Opens Y} {V : Opens Z}
    (b : Binary P Q M) (c : Chart P R U) (d : Chart Q B V)

theorem rectangle_mono {f k : Hom (Spec K S) (Spec K (R ⊗[K] B))}
    (e : (b.rectangle c d).comp f = (b.rectangle c d).comp k) : f = k := by
  obtain ⟨u,rfl⟩ := Spec.map_bijective.2 f
  obtain ⟨v,rfl⟩ := Spec.map_bijective.2 k
  have eq (l : R ⊗[K] B →ₐ[K] S) :
      (b.rectangle c d).comp (Spec.map l) =
      b.pair (c.fromSpec (l.comp includeLeft)) (d.fromSpec (l.comp includeRight)) := by
    rw [rectangle,b.natural,c.map_comp,d.map_comp]
  rw [eq,eq] at e
  apply congrArg Spec.map
  apply Algebra.TensorProduct.ext
  · apply c.fromSpec_injective
    exact (b.left _ _).symm.trans ((congrArg (Hom.comp b.fst) e).trans (b.left _ _))
  · apply d.fromSpec_injective
    exact (b.right _ _).symm.trans ((congrArg (Hom.comp b.snd) e).trans (b.right _ _))

def dom : Opens D := Char2Atlas.preimage b.fst.cont U ⊓ Char2Atlas.preimage b.snd.cont V

theorem landing (x : PrimeSpectrum (R ⊗[K] B)) :
    (b.rectangle c d).pt x ∈ b.dom (U := U) (V := V) := by
  let l : R →ₐ[K] R ⊗[K] B := includeLeft
  let r : B →ₐ[K] R ⊗[K] B := includeRight
  have hl : b.fst.comp (b.rectangle c d) = c.fromSpec l := b.left _ _
  have hr : b.snd.comp (b.rectangle c d) = d.fromSpec r := b.right _ _
  change (b.fst.comp (b.rectangle c d)).pt x ∈ U ∧ (b.snd.comp (b.rectangle c d)).pt x ∈ V
  rw [hl,hr]
  exact ⟨c.from_mem l x,d.from_mem r x⟩

theorem rectangle_tests (f : Hom (Spec K S) M) :
    (∀ x, f.pt x ∈ b.dom (U := U) (V := V)) ↔
      ∃! u : Hom (Spec K S) (Spec K (R ⊗[K] B)), (b.rectangle c d).comp u = f := by
  constructor
  · intro m
    let l := c.read (b.fst.comp f) (fun x => (m x).1)
    let r := d.read (b.snd.comp f) (fun x => (m x).2)
    have hl : c.fromSpec l = b.fst.comp f := c.fromSpec_read _ _
    have hr : d.fromSpec r = b.snd.comp f := d.fromSpec_read _ _
    have h : (b.rectangle c d).comp (Spec.map (productMap l r)) = f := by
      rw [b.specialize,hl,hr]
      exact b.ext (b.left _ _) (b.right _ _)
    exact ⟨_,h, fun _ hu => b.rectangle_mono c d (hu.trans h.symm)⟩
  · rintro ⟨u,rfl,_⟩ x
    exact b.landing c d (u.pt x)

theorem rectangle_range :
    Set.range (b.rectangle c d).pt = (b.dom (U := U) (V := V) : Set D) := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    exact b.landing c d q
  intro m
  obtain ⟨u,h,_⟩ := (b.rectangle_tests c d (canonicalPoint M y)).mp (fun _ => m)
  exact ⟨u.pt ⊥,congrArg (fun f => Hom.pt f ⊥) h⟩

#print axioms rectangle_mono
#print axioms rectangle_tests
#print axioms rectangle_range

end
end TargetBridge.Binary
