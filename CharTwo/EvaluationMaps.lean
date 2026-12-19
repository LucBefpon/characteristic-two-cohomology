import CharTwo.PolynomialComparison

/-!
# Functoriality on the reduced varieties

All maps of affine schemes here are constructed on coordinate rings. The
reduced equalizer of inversion and the identity represents involutions on
reduced test algebras. Restriction on each side is natural for arbitrary
group homomorphisms, independently of any choice of dense orbits.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]

theorem radical_le_ker (I : Ideal A) (f : A →ₐ[K] R) (hR : IsReduced R)
    (h : I ≤ RingHom.ker f) : I.radical ≤ RingHom.ker f := by
  rintro x ⟨n, hn⟩
  have he : f (x ^ n) = 0 := h hn
  rw [map_pow] at he
  exact IsNilpotent.eq_zero (show IsNilpotent (f x) from ⟨n, he⟩)

namespace AffineGroup
variable (G : AffineGroup K A)

/-- The universal involution, over the coordinate ring of the reduced locus. -/
def universalI : G.Point G.Involutions := ⟨Inversion.restrict G.σ⟩

theorem point_sq_iff (x : G.Point R) : x ^ 2 = 1 ↔ ∀ a, x.eval (G.σ a) = x.eval a := by
  rw [sq]
  constructor
  · intro h a
    exact congrArg (fun y : G.Point R => y.eval a) (inv_eq_of_mul_eq_one_right h)
  · intro h
    have e : x⁻¹ = x := Point.ext (AlgHom.ext h)
    exact (congrArg (fun y => y * x) e.symm).trans (inv_mul_cancel _)

theorem universalI_sq : G.universalI ^ 2 = 1 :=
  (G.point_sq_iff _).mpr (Inversion.restrict_apply G.σ)

theorem involution_ker [IsReduced R] (x : G.Point R) :
    (Inversion.equations G.σ).radical ≤ RingHom.ker x.eval ↔ x ^ 2 = 1 := by
  rw [G.point_sq_iff]
  constructor
  · intro h a
    have he : x.eval (a - G.σ a) = 0 := h (Ideal.le_radical (Ideal.subset_span ⟨a, rfl⟩))
    rwa [map_sub, sub_eq_zero, eq_comm] at he
  · intro h
    apply radical_le_ker _ _ inferInstance
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact RingHom.mem_ker.mpr (by rw [map_sub, h, sub_self])

def involutionPoints [IsReduced R] :
    (G.Involutions →ₐ[K] R) ≃ {x : G.Point R // x ^ 2 = 1} where
  toFun f := ⟨Point.extend f G.universalI, by rw [← map_pow, G.universalI_sq, map_one]⟩
  invFun x := Ideal.Quotient.liftₐ _ x.val.eval (fun _ hx => (G.involution_ker x.val).mpr x.property hx)
  left_inv f := by
    apply AlgHom.ext
    intro a
    obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ a
    rfl
  right_inv _ := rfl

namespace Hom
variable {G} {H : AffineGroup K B} (f : G.Hom H)

/-- Restriction of a homomorphism to the two reduced involution schemes. -/
def pullI : H.Involutions →ₐ[K] G.Involutions :=
  let := Inversion.locus_reduced G.σ
  (H.involutionPoints (R := G.Involutions)).symm
    ⟨f.point G.universalI, by rw [← map_pow, G.universalI_sq, map_one]⟩

@[simp] theorem pullI_restrict (a : B) :
    f.pullI (Inversion.restrict H.σ a) = Inversion.restrict G.σ (f.pull a) := rfl

variable [CharP K 2]

theorem evalT_natural (x : H.T) : G.evalT (f.pullT x) = f.pullI (H.evalT x) := by
  obtain ⟨a, rfl⟩ := Symbol.cls_surjective _ x
  rfl

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cone_ker :
    H.polyD.equations.radical ≤ RingHom.ker (G.polyD.restrict.comp f.pullQ) := by
  apply radical_le_ker _ _ G.polyD.cone_reduced
  apply Ideal.span_le.mpr
  rintro _ ⟨p, rfl⟩
  change G.polyD.restrict (f.pullQ (H.polyD.d p)) = 0
  rw [← f.pullQ_d, Differential.restrict_boundary]

/-- Pullback on the reduced restricted nullcones, induced by the differential. -/
def pullN : H.Cone →ₐ[K] G.Cone :=
  Ideal.Quotient.liftₐ _ (G.polyD.restrict.comp f.pullQ) (fun _ h => f.cone_ker h)

@[simp] theorem pullN_restrict (a : H.Q) :
    f.pullN (H.polyD.restrict a) = G.polyD.restrict (f.pullQ a) := rfl

theorem evalH_natural (x : H.H) : G.evalH (f.pullH x) = f.pullN (H.evalH x) := by
  rw [G.evalH_compare, f.comparison_natural, H.evalH_compare]
  obtain ⟨z, hz⟩ := H.polyD.cls_surjective (H.comparison x)
  rw [← hz]
  rfl

end Hom

variable {G}

def actI (g : G.Point K) : G.Involutions →ₐ[K] G.Involutions := (conjugate g).pullI

variable [CharP K 2]

theorem evalT_equivariant (g : G.Point K) (x : G.T) :
    G.evalT (actT g x) = actI g (G.evalT x) := (conjugate g).evalT_natural x

variable [Algebra.FiniteType K A]

def actN (g : G.Point K) : G.Cone →ₐ[K] G.Cone := (conjugate g).pullN

theorem evalH_equivariant (g : G.Point K) (x : G.H) :
    G.evalH (actH g x) = actN g (G.evalH x) := (conjugate g).evalH_natural x

end AffineGroup
end
end CharTwo
