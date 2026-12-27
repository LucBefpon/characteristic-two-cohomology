import PhaseTwo.CoverUniversalFieldDerived

/-!
# Maps between simply connected derived covers

Each induced map is uniquely determined by the square over the original
reductive groups. This gives strict identity and composition laws.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

variable {D E R : Type}
    [CommRing D] [Algebra K D] [CommRing E] [Algebra K E] [CommRing R] [Algebra K R]
    {G : AffineGroup K D} {J : AffineGroup K E} {W : AffineGroup K R}
    [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K D]
    [Algebra.FiniteType K E]

open _root_.PhaseTwo.Commutator

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C] [Algebra.FiniteType K R]
    {r : G.Reductive} {s : H.Reductive} {t : J.Reductive}
    {a : Y.Hom (group r)} {b : Z.Hom (group s)} {c : W.Hom (group t)}

def projection (r : G.Reductive) (a : Y.Hom (group r)) : Y.Hom G := (incl r).comp a

omit [Algebra.FiniteType K C] in
theorem projection_cancel (hy : Y.Reductive) (hb : CentralIsogeny b)
    {u v : Y.Hom Z} (h : (projection s b).comp u = (projection s b).comp v) : u = v := by
  have he : b.comp u = b.comp v := (closed s).cancel h
  exact reductive_cancel hy hb he

theorem lift_over_derived (ha : SchemeCover a) (hb : CentralIsogeny b)
    (f : G.Hom H) : ∃! u : Y.Hom Z, b.comp u = (derivedMap r s f).comp a :=
  ha.simply.lift (ha.semisimple r) _ hb

def derivedLift (ha : SchemeCover a) (hb : CentralIsogeny b)
    (f : G.Hom H) : Y.Hom Z := (lift_over_derived ha hb f).exists.choose

theorem derivedLift_over (ha : SchemeCover a) (hb : CentralIsogeny b)
    (f : G.Hom H) :
    b.comp (derivedLift ha hb f) = (derivedMap r s f).comp a :=
  (lift_over_derived ha hb f).exists.choose_spec

theorem derivedLift_commute (ha : SchemeCover a) (hb : CentralIsogeny b)
    (f : G.Hom H) :
    (projection s b).comp (derivedLift ha hb f) = f.comp (projection r a) := by
  change (incl s).comp (b.comp (derivedLift ha hb f)) = _
  rw [derivedLift_over]
  change ((incl s).comp (derivedMap r s f)).comp a = _
  rw [derivedMap_commute]
  rfl

theorem derivedLift_unique (ha : SchemeCover a) (hb : CentralIsogeny b)
    (f : G.Hom H) {u : Y.Hom Z}
    (hu : (projection s b).comp u = f.comp (projection r a)) :
    u = derivedLift ha hb f :=
  projection_cancel ha.reductive hb (hu.trans (derivedLift_commute ha hb f).symm)

theorem derivedLift_id (ha : SchemeCover a) :
    derivedLift ha ha.isogeny (Hom.id G) = Hom.id Y :=
  (derivedLift_unique ha ha.isogeny (Hom.id G) rfl).symm

theorem derivedLift_comp (ha : SchemeCover a) (hb : SchemeCover b) (hc : CentralIsogeny c)
    (f : G.Hom H) (g : H.Hom J) :
    derivedLift ha hc (g.comp f) =
      (derivedLift hb hc g).comp (derivedLift ha hb.isogeny f) := by
  symm
  apply derivedLift_unique
  change ((projection t c).comp (derivedLift hb hc g)).comp (derivedLift ha hb.isogeny f) = _
  rw [derivedLift_commute]
  change g.comp ((projection s b).comp (derivedLift ha hb.isogeny f)) = _
  rw [derivedLift_commute]
  rfl


def derivedIso (ha : SchemeCover a) (hb : SchemeCover b) (e : G.Isomorphism H) :
    Y.Isomorphism Z where
  hom := derivedLift ha hb.isogeny e.hom
  inv := derivedLift hb ha.isogeny e.inv
  left := by rw [← derivedLift_comp,e.left,derivedLift_id]
  right := by rw [← derivedLift_comp,e.right,derivedLift_id]

theorem derivedIso_unique (ha : SchemeCover a) (hb : SchemeCover b) (e : G.Isomorphism H) :
    ∃! u : Y.Isomorphism Z, (projection s b).comp u.hom = e.hom.comp (projection r a) :=
  ⟨derivedIso ha hb e,derivedLift_commute ha hb.isogeny e.hom,
    fun _ hu => iso_hom_injective (derivedLift_unique ha hb.isogeny e.hom hu)⟩

end PhaseTwo.CoverField
