import PhaseTwo.ChartWord
import Mathlib.RingTheory.FiniteType

/-!
# Products with affine spaces, with coefficient ring over the base
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open MvPolynomial
variable {ι : Type}

abbrev constants (K ι B : Type) [Field K] [CommRing B] [Algebra K B] :
    B →ₐ[K] MvPolynomial ι B := IsScalarTower.toAlgHom K B _

def poly (p : B →ₐ[K] R) (x : ι → R) : MvPolynomial ι B →ₐ[K] R :=
  { MvPolynomial.eval₂Hom p.toRingHom x with
    commutes' := fun k => by
      change MvPolynomial.eval₂Hom p.toRingHom x (C (algebraMap K B k)) = _
      rw [eval₂Hom_C]
      exact p.commutes k }

@[simp] theorem poly_C (p : B →ₐ[K] R) (x : ι → R) (b : B) : poly p x (C b) = p b :=
  eval₂Hom_C _ _ _

@[simp] theorem poly_X (p : B →ₐ[K] R) (x : ι → R) (i : ι) : poly p x (X i) = x i :=
  eval₂_X _ _ _

theorem poly_constants (p : B →ₐ[K] R) (x : ι → R) :
    (poly p x).comp (constants K ι B) = p := AlgHom.ext fun b => poly_C _ _ b

theorem poly_ext {p q : MvPolynomial ι B →ₐ[K] R} (hc : ∀ b, p (C b) = q (C b))
    (hx : ∀ i, p (X i) = q (X i)) : p = q :=
  MvPolynomial.algHom_ext' (AlgHom.ext hc) hx

theorem poly_eta (q : MvPolynomial ι B →ₐ[K] R) :
    poly (q.comp (constants K ι B)) (fun i => q (X i)) = q := by
  apply poly_ext
  · exact fun b => poly_C _ _ b
  · exact fun i => poly_X _ _ i

theorem comp_poly (f : R →ₐ[K] D) (p : B →ₐ[K] R) (x : ι → R) :
    f.comp (poly p x) = poly (f.comp p) (f ∘ x) := by
  apply poly_ext <;> intro i <;> simp only [AlgHom.comp_apply,poly_C,poly_X,Function.comp_apply]

theorem poly_eq {p q : B →ₐ[K] R} {x y : ι → R} :
    poly p x = poly q y ↔ p = q ∧ x = y := by
  refine ⟨fun e => ⟨?_,?_⟩,fun ⟨e,e'⟩ => by rw [e,e']⟩
  · rw [← poly_constants p x,← poly_constants q y,e]
  · exact funext fun i => (poly_X p x i).symm.trans
      ((DFunLike.congr_fun e (X i)).trans (poly_X q y i))

theorem poly_smooth (ι : Type) (h : InfSmooth K B) : InfSmooth K (MvPolynomial ι B) := by
  intro D R _ _ _ _ p hp hs q
  obtain ⟨a,ha⟩ := h p hp hs (q.comp (constants K ι B))
  choose t ht using hp
  refine ⟨poly a (fun i => t (q (X i))),?_⟩
  rw [comp_poly,ha]
  exact (congrArg (poly _) (funext fun i => ht (q (X i)))).trans (poly_eta q)

theorem poly_type (K ι B : Type) [Field K] [CommRing B] [Algebra K B]
    [Finite ι] [Algebra.FiniteType K B] : Algebra.FiniteType K (MvPolynomial ι B) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K B) inferInstance

def Motion.atR (u : Motion G ι) (x : ι → R) : G.Point R :=
  Point.extend (MvPolynomial.aeval x) u.word

theorem Motion.extend_atR (u : Motion G ι) (x : ι → R) (f : R →ₐ[K] D) :
    Point.extend f (u.atR x) = u.atR (f ∘ x) := by
  have he : f.comp (MvPolynomial.aeval x) = MvPolynomial.aeval (f ∘ x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,Function.comp_apply]
  rw [atR,Point.extend_extend,he]
  rfl

def parcel (p : N.Point R) (x y : ι → R) : MvPolynomial (ι ⊕ ι) B →ₐ[K] R :=
  poly p.eval (Sum.elim x y)

theorem parcel_eq {p q : N.Point R} {x y x' y' : ι → R} :
    parcel p x y = parcel q x' y' ↔ p = q ∧ x = x' ∧ y = y' := by
  rw [parcel,parcel,poly_eq]
  refine ⟨fun ⟨e,e'⟩ => ⟨Point.ext e,funext fun i => congrFun e' (Sum.inl i),
    funext fun i => congrFun e' (Sum.inr i)⟩,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem comp_parcel (f : R →ₐ[K] D) (p : N.Point R) (x y : ι → R) :
    f.comp (parcel p x y) = parcel (Point.extend f p) (f ∘ x) (f ∘ y) := by
  rw [parcel,comp_poly,parcel]
  exact congrArg (poly _) (funext fun i => by cases i <;> rfl)

theorem as_parcel (N : AffineGroup K B) (q : MvPolynomial (ι ⊕ ι) B →ₐ[K] R) :
    ∃ (p : N.Point R) (x y : ι → R), q = parcel p x y := by
  refine ⟨⟨q.comp (constants K _ B)⟩,fun i => q (X (Sum.inl i)),fun i => q (X (Sum.inr i)),?_⟩
  refine (poly_eta q).symm.trans ?_
  exact congrArg (poly _) (funext fun i => by cases i <;> rfl)

end
end PhaseTwo.Chart
