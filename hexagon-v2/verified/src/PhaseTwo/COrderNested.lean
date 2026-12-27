import PhaseTwo.COrderDegree
import PhaseTwo.COrderAction

/-!
# Restrictions on an arbitrary interval of the orbit poset
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x y z : Null G}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem quotient_equivariant {B C D : Type} [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {Z : G.AlgebraAction D}
    {a : B →ₐ[K] C} {b : B →ₐ[K] D} {f : C →ₐ[K] D}
    (ha : X.Equivariant Y a) (hb : X.Equivariant Z b)
    (hs : Function.Surjective a) (he : ∀ r, f (a r) = b r) : Y.Equivariant Z f := by
  apply equivariant_action.mpr
  intro u v
  obtain ⟨v,rfl⟩ := hs v
  rw [he,hb.on_rep,ha.on_rep,he]

def lieQuotient (h : coneIdeal x ≤ coneIdeal y) : Coord x.property →ₐ[K] Coord y.property :=
  Ideal.Quotient.liftₐ _ (quotient y.property) (fun _ hx => (quotient_zero _ _).mpr (h hx))

def groupQuotient (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    GroupCoord red x →ₐ[K] GroupCoord red y :=
  Ideal.Quotient.liftₐ _ (groupRes red y) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((inclusion_iff red _ _).mp h hx))

theorem lieQuotient_rational (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    (lieAct red x).Equivariant (lieAct red y) (lieQuotient h) :=
  quotient_equivariant (cone_model red.smooth x.property).equiv (cone_model red.smooth y.property).equiv
    (quotient_surjective _) (fun _ => rfl)

theorem groupQuotient_rational (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    (groupAction red x).Equivariant (groupAction red y) (groupQuotient red h) :=
  quotient_equivariant (group_model red x).equiv (group_model red y).equiv
    (group_model red x).onto (fun _ => rfl)

def lieRestriction (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    lieRing red x →ₐ[K] lieRing red y :=
  ((lieQuotient h).comp (lieRing red x).val).codRestrict _
    (fun a => Equivariant.on_first (lieQuotient_rational red h) a.property)

def groupRestriction (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    groupRing red x →ₐ[K] groupRing red y :=
  ((groupQuotient red h).comp (groupRing red x).val).codRestrict _
    (fun a => Equivariant.on_first (groupQuotient_rational red h) a.property)

theorem lieRestriction_ext (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) (a : G.FirstExt) :
    lieRestriction red h (fromExt red x a) = fromExt red y a := rfl

theorem groupRestriction_tate (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) (a : G.T) :
    groupRestriction red h (fromTate red x a) = fromTate red y a := rfl

theorem lieRestriction_rational (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    (onLieRing red x).Equivariant (onLieRing red y) (lieRestriction red h) :=
  quotient_equivariant (fromExt_rational red x) (fromExt_rational red y)
    (fromExt_surj red x) (lieRestriction_ext red h)

theorem groupRestriction_rational (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    (onGroupRing red x).Equivariant (onGroupRing red y) (groupRestriction red h) :=
  quotient_equivariant (fromTate_rational red x) (fromTate_rational red y)
    (fromTate_surj red x) (groupRestriction_tate red h)

theorem lieRestriction_strict (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) (q : ℕ) :
    (polynomial red x q).map (lieRestriction red h).toLinearMap = polynomial red y q := by
  apply Submodule.ext
  intro a
  rw [polynomial_lift red y]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (polynomial_lift red x q b).mp hb
    exact ⟨v,hv,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,(polynomial_lift red x q _).mpr ⟨v,hv,rfl⟩,rfl⟩

theorem groupRestriction_strict (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y)
    (q : ℕ) (a : groupRing red y) :
    a ∈ orderAtOne red y q ↔
      ∃ b ∈ orderAtOne red x q, groupRestriction red h b = a := by
  constructor
  · intro ha
    obtain ⟨t,ht,rfl⟩ := (order_is_image red y q a).mp ha
    exact ⟨_,tate_filtered red x q t ht,rfl⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨t,ht,rfl⟩ := (order_is_image red x q b).mp hb
  exact tate_filtered red y q t ht

end
end PhaseTwo.Orbit
