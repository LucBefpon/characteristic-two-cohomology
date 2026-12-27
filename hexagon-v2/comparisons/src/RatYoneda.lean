import RatSequenceUnit

/-!
# The conventional class of an extension agrees with the printed class

For every positive length, apply the connecting maps to 1 at the right
end. The comparison sends the result to the class of that very sequence.
This computes the map on representatives, before passing to the quotient
by zigzags. The normalized external universal model may be arbitrary.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar Bar.Alternate Bar.FiniteGroup Bar.Resolution
open TermsFixed
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower dualFinite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n : ℕ}

namespace Strings
variable [Module.Finite K A] (J : RationalTerms G)
local notation "ε" => Dual.augmentation G

theorem match_cycle (u : J.model.Comparison (standard ε))
    (w : (inv J).Z n) (z : Yoneda.Cycle ε) (hz : z.val ∈ piece K (V ε) n)
    (e : u.map (J.inclusion n w.val.val) = Yoneda.into ε z (generator ε)) :
    u.onCycles (toCycles J n w) =
      (standard ε).restrict (liftCycles ε z) (q := n) (lift_degree ε hz) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro c
  rw [← generator_smul ε c, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  apply congrArg (val ε c • ·)
  exact (congrArg u.map (toCycles_one J w)).trans
    (e.trans (LinearMap.congr_fun (Yoneda.lift_unitMap ε z) (generator ε)).symm)

theorem from_class (u : J.model.Comparison (standard ε))
    (w : (inv J).Z n) (z : Yoneda.Cycle ε) (hz : z.val ∈ piece K (V ε) n)
    (e : u.map (J.inclusion n w.val.val) = Yoneda.into ε z (generator ε)) :
    J.model.equiv (standard ε)
      (J.model.fromHom n (homCohomology J n ((inv J).cls n w))) =
        homotopyClass ε (liftCycles ε z) := by
  have h := (u.natural (toCycles J n w)).trans
    (congrArg ((standard ε).classOf n) (match_cycle J u w z hz e))
  exact (J.model.fromHom_transport (standard ε) (J.model.classOf n (toCycles J n w))).symm.trans
    ((congrArg ((standard ε).fromHom n) h).trans
      ((standard ε).fromHom_restrict (liftCycles ε z) (q := n) (lift_degree ε hz)))

end Strings

namespace First
open Strings
variable [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist

theorem toFirst_normalized (J : RationalTerms G.firstGroup)
    (u : J.model.Comparison (standard G.aug))
    (w : (inv J).Z n) (z : Yoneda.Cycle G.aug) (hz : z.val ∈ Bar.piece K G.Aug n)
    (e : u.map (J.inclusion n w.val.val) = Yoneda.into G.aug z (generator G.aug)) :
    (toFirst G J n ((inv J).cls n w)).val = homotopyClass G.aug (liftCycles G.aug z) := by
  refine ((G.alternateExt J.model).symm_apply_apply _).symm.trans ?_
  exact (congrArg (G.alternateExt J.model).symm (toFirst_val G J ((inv J).cls n w))).trans
    (from_class J u w z hz e)

theorem comparison_sequence (e : Yoneda.Self G.aug n) :
    comparison G (n+1) (Strings.value G.firstGroup (Delta.invZero G.firstGroup) e) =
      G.extensionClass (n+1) (Yoneda.Extension.positive e).project := by
  let J := trivialResolution G.firstGroup
  let u := J.model.compare (standard G.aug)
  obtain ⟨z, hz, he⟩ := checked G.firstGroup u e
  apply Subtype.ext
  exact (congrArg (fun x => (comparison G (n+1) x).val)
    (representative_cls G.firstGroup e).symm).trans
    ((toFirst_normalized G J u (representative G.firstGroup e) z hz.degree he).trans
      ((G.yoneda_derived_cycle _ z hz).symm.trans (G.extensionClass_val _).symm))

theorem external_sequence (T : Delta G.firstGroup) (d : T.AtZero) (h : T.Universal)
    (e : Yoneda.Self G.aug n) :
    external G T d h (n+1) (Strings.value G.firstGroup d e) =
      G.extensionClass (n+1) (Yoneda.Extension.positive e).project :=
  (congrArg (comparison G (n+1))
    (value_natural G.firstGroup d (Delta.invZero G.firstGroup) h
      (derived_universal G.firstGroup) e)).trans (comparison_sequence G e)

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.First.toFirst_normalized
#print axioms CharTwo.RatCoh.First.comparison_sequence
#print axioms CharTwo.RatCoh.First.external_sequence
