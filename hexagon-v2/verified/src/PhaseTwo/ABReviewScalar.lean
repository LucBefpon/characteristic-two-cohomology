import PhaseTwo.ABReviewCentral
import AstraSprint.GeometricLevi

/-! # Scalar extension and rational detection of centralizers -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K A} {G : AffineGroup K B} {T : AffineGroup K C}
    {ι : L.Hom G} {τ : T.Hom G}


theorem centralizes_at_points (h : T.separating) {x : G.Point K} :
    Centralizes τ x ↔ ∀ t : T.Point K, τ.point t * x = x * τ.point t := by
  constructor
  · exact fun hx t => hx (AlgHom.id K K) t
  intro hx S _ _ p t
  have he : ((conjugate x).comp τ).pull = τ.pull := by
    apply AlgHom.ext
    intro b
    apply h
    intro z
    have hc : (conjugate x).point (τ.point z) = τ.point z := by
      rw [conjugate_point,show base K x = x from rfl,mul_assoc,hx,inv_mul_cancel_left]
    exact congrArg (fun g => g.eval b) hc
  have hp : Point.extend p x = base S x :=
    Point.ext (AlgHom.ext fun a => by
      change p (x.eval a) = algebraMap K S (x.eval a)
      simpa only [Algebra.algebraMap_self_apply] using p.commutes (x.eval a))
  have ht : (conjugate x).point (τ.point t) = τ.point t :=
    Point.ext (congrArg (t.eval.comp ·) he)
  rw [conjugate_point,mul_assoc] at ht
  rw [hp]
  exact inv_mul_eq_iff_eq_mul.mp ht

variable (E : Type) [Field E] [Algebra K E]

theorem closed_scalar (h : ι.ClosedImmersion) : (ι.scalarExtension E).ClosedImmersion :=
  CharTwo.AstraSprint.closed_base_change (ι := ι) h E

theorem centralizes_scalar [Algebra E R] [IsScalarTower K E R]
    (x : (G.extendField E).Point R) :
    Centralizes (τ.scalarExtension E) x ↔ Centralizes τ (G.restrictPoint E R x) := by
  constructor
  · intro h S _ _ p t
    let q := p.comp (IsScalarTower.toAlgHom K E R)
    let : Algebra E S := q.toRingHom.toAlgebra
    let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun k => (q.commutes k).symm
    let p' : R →ₐ[E] S := { p.toRingHom with commutes' := fun _ => rfl }
    have he := congrArg (G.restrictPoint E S) (h p' ((T.restrictPoint E S).symm t))
    rw [map_mul,map_mul,τ.scalarExtension_point E,MulEquiv.apply_symm_apply,
      G.restrictPoint_natural] at he
    exact he
  intro h S _ _ p t
  let : Algebra K S := Algebra.compHom S (algebraMap K E)
  let : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (G.restrictPoint E S).injective
  rw [map_mul,map_mul,τ.scalarExtension_point E,G.restrictPoint_natural]
  exact h _ _

theorem IsCentralizer.scalar (h : IsCentralizer ι τ) :
    IsCentralizer (ι.scalarExtension E) (τ.scalarExtension E) := by
  constructor
  · intro R _ _
    exact (closed_scalar E h.closed).injective
  intro R _ _ x
  let : Algebra K R := Algebra.compHom R (algebraMap K E)
  let : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [centralizes_scalar E,← h.image]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨_,(ι.scalarExtension_point E m).symm⟩
  rintro ⟨m,hm⟩
  refine ⟨(L.restrictPoint E R).symm m,(G.restrictPoint E R).injective ?_⟩
  rw [ι.scalarExtension_point E,MulEquiv.apply_symm_apply,hm]


end
end PhaseTwo.ABReview
