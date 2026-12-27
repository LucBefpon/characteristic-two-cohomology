import TargetBridgeAffineMap

/-!
Take a product over K with its universal property tested only by spectra.
All points, section maps and stalk maps belong to the given spaces.
No description of the points of the product in tensor coordinates is assumed.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K Y Z D : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D]

structure Binary (P : LRS K Y) (Q : LRS K Z) (M : LRS K D) where
  fst : Hom M P
  snd : Hom M Q
  universal : ∀ {B : Type} [CommRing B] [Algebra K B]
    (f : Hom (Spec K B) P) (g : Hom (Spec K B) Q),
    ∃! u : Hom (Spec K B) M, fst.comp u = f ∧ snd.comp u = g

variable {P : LRS K Y} {Q : LRS K Z} {M : LRS K D}
    {R B C : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {U : Opens Y} {V : Opens Z}

theorem Chart.map_comp (c : Chart P R U) (v : R →ₐ[K] B) (w : B →ₐ[K] C) :
    (c.fromSpec v).comp (Spec.map w) = c.fromSpec (w.comp v) := by
  apply c.hom_ext (fun p => c.from_mem v (comap w.toRingHom p)) (c.from_mem _)
  intro p r
  exact (congrArg ((Spec.map w).map p) (c.from_coord v (comap w.toRingHom p) r)).trans
    ((Spec.map_coord w p (v r)).trans (c.from_coord (w.comp v) p r).symm)

namespace Binary
variable (b : Binary P Q M)

def pair (f : Hom (Spec K R) P) (g : Hom (Spec K R) Q) : Hom (Spec K R) M :=
  (b.universal f g).choose

theorem left (f : Hom (Spec K R) P) (g : Hom (Spec K R) Q) : b.fst.comp (b.pair f g) = f :=
  (b.universal f g).choose_spec.1.1

theorem right (f : Hom (Spec K R) P) (g : Hom (Spec K R) Q) : b.snd.comp (b.pair f g) = g :=
  (b.universal f g).choose_spec.1.2

theorem ext {f g : Hom (Spec K R) M} (h : b.fst.comp f = b.fst.comp g)
    (k : b.snd.comp f = b.snd.comp g) : f = g :=
  (b.universal (b.fst.comp g) (b.snd.comp g)).unique ⟨h,k⟩ ⟨rfl,rfl⟩

theorem natural (f : Hom (Spec K R) P) (g : Hom (Spec K R) Q)
    (u : Hom (Spec K B) (Spec K R)) :
    (b.pair f g).comp u = b.pair (f.comp u) (g.comp u) := by
  apply b.ext
  · exact (congrArg (fun v => Hom.comp v u) (b.left f g)).trans (b.left _ _).symm
  · exact (congrArg (fun v => Hom.comp v u) (b.right f g)).trans (b.right _ _).symm

/-- Restrict along the two actual affine maps from Spec of the tensor product. -/
def rectangle (c : Chart P R U) (d : Chart Q B V) :
    Hom (Spec K (R ⊗[K] B)) M :=
  b.pair (c.fromSpec includeLeft) (d.fromSpec includeRight)

theorem specialize (c : Chart P R U) (d : Chart Q B V) (u : R →ₐ[K] C) (v : B →ₐ[K] C) :
    (b.rectangle c d).comp (Spec.map (productMap u v)) = b.pair (c.fromSpec u) (d.fromSpec v) := by
  have l : (productMap u v).comp (includeLeft : R →ₐ[K] R ⊗[K] B) = u :=
    AlgHom.ext (product_left u v)
  have r : (productMap u v).comp (includeRight : B →ₐ[K] R ⊗[K] B) = v :=
    AlgHom.ext (product_right u v)
  rw [rectangle, b.natural, c.map_comp, d.map_comp, l, r]

#print axioms Chart.map_comp
#print axioms rectangle
#print axioms specialize

end Binary
end
end TargetBridge
