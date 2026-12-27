import PhaseTwo.FrobeniusActionInduced

/-! # The graded conversion is a rational isomorphism on the geometric field -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded
variable {J : Increasing K R}
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : G.AlgebraAction J.Gr} {V : G.frobeniusTwist.AlgebraAction J.Gr}

omit [CharP K 2] in
theorem point_term (hY : J.Induced X Y) (m : ℤ) (x : J.space m) (g : G.Point K) :
    ∃ h : X.act g x.val ∈ J.space m, Y.act g (J.term m x) = J.term m ⟨_,h⟩ := by
  simp only [AlgebraAction.act_apply]
  exact hY m x (G.pointDual g)

variable {P : Increasing K (Untwist K R)} (h : ∀ m, P.space m = Untwist.sub (J.space m))

theorem grEquiv_grade (m : ℤ) (x : Untwist K J.Gr) :
    grEquiv h x ∈ P.grade m ↔ x ∈ Untwist.sub (J.grade m) := by
  constructor
  · rintro ⟨y,hy⟩
    have hy' : Untwist.val y.val ∈ J.space m := by
      change y.val ∈ Untwist.sub (J.space m)
      rw [← h]
      exact y.property
    refine ⟨⟨_,hy'⟩, (Untwist.of K J.Gr).injective ((grEquiv h).injective ?_)⟩
    rw [grEquiv_term]
    exact hy
  · rintro ⟨y,hy⟩
    refine ⟨⟨_,convert_mem h y⟩,?_⟩
    rw [← grEquiv_term,hy]
    rfl

variable [Algebra.FiniteType K A] [IsAlgClosed K]

theorem grEquiv_rational (s : G.Smooth)
    (hf : Representation.FactorsFrobenius X.rep) (hg : Representation.FactorsFrobenius Y.rep)
    {W : G.AlgebraAction P.Gr} (hY : J.Induced X Y) (hW : P.Induced (X.untwist s hf) W) :
    RationalIso (Y.untwist s hg) W (grEquiv h) := by
  apply rationalIso_of_points (G.separating_of_smooth s)
  intro g z
  obtain ⟨z,rfl⟩ := (Untwist.of K J.Gr).surjective z
  rw [Y.untwist_act,Untwist.val_of]
  induction z using J.induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | hom m x =>
    obtain ⟨hy,ey⟩ := point_term hY m x g
    rw [ey,grEquiv_term,grEquiv_term]
    obtain ⟨hw,ew⟩ := point_term hW m ⟨_,convert_mem h x⟩ g
    rw [ew]
    apply congrArg (P.term m)
    apply Subtype.ext
    exact X.untwist_act s hf g (Untwist.of K R x.val)

end PhaseTwo.FrobeniusAction
