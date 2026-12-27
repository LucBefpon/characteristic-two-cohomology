import PhaseTwo.DerivedCoverReductive
import PhaseTwo.DerivedTorus

/-!
# Finite-dimensional bounds for the normalized roots
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

theorem power_covariant {f r : A} {n : ℕ} {g u : G.Point K} {c : K} (hn : 0 < n)
    (hr : G.rightPull g f * f^(n-1) = r^n) (hf : G.regularL u f = c • f) :
    (G.regularL u r)^n = (c • r)^n := by
  have he : Arc.leftPull u (G.rightPull g f) = c • G.rightPull g f :=
    (G.commutesLR u g f).trans (by rw [hf,map_smul];rfl)
  change (Arc.leftPull u r)^n = _
  rw [← map_pow,smul_pow,← hr,map_mul,he,map_pow,
    show Arc.leftPull u f = _ from hf,smul_pow,smul_mul_assoc,mul_smul_comm,
    smul_smul,← pow_succ',Nat.sub_add_cancel hn]

abbrev opposed (F : G.Flag) : G.Flag where
  rank := F.rank
  T := F.T
  maximal := F.maximal
  plus := F.minus
  minus := F.plus
  positive := F.negative
  negative := F.positive
  opposite := (inf_comm _ _).trans F.opposite

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem root_bound (red : G.Reductive) (d : F.Data) (a : F.P) (ha : d.Dominant a) :
    ∃ W : Submodule K A, Module.Finite K W ∧
      ∀ {n : ℕ}, 0 < n → ∀ (g : G.Point K) (r : A),
        G.rightPull g (principalMinor red F d a ha) *
          principalMinor red F d a ha^(n-1) = r^n → r ∈ W := by
  let := red.domain
  obtain ⟨v⟩ := (opposed F).data_exists red
  let f := principalMinor red F d a ha
  let W := (v.inducedSpace (-a)).comap G.σ.toLinearMap
  have hs := G.separating_of_smooth red.smooth
  have hi : Function.Injective G.regular := fun _ _ h => hs (congrFun h)
  refine ⟨W,?_,?_⟩
  · let L := (G.regular.toLinearMap.comp G.σ.toLinearMap).comp W.subtype
    let m := L.codRestrict (v.nabla (-a)) (fun x => v.mem_inducedSpace.mp x.property)
    let := v.nabla_any_finite red (-a)
    exact Module.Finite.of_injective m (fun _ _ h =>
      Subtype.ext (G.involutive.injective (hi (congrArg Subtype.val h))))
  intro n hn g r hr
  change G.σ r ∈ v.inducedSpace (-a)
  rw [induced_iff hs,neg_neg]
  constructor
  · intro t
    change G.regularR (F.T.τ t) (G.σ r) = (character a t : K) • G.σ r
    rw [← G.regular_inv,← map_smul]
    congr 1
    choose s hs' using fun i => roots_units (t i) hn
    have ht : s^n = t := funext fun i => (Pi.pow_apply s n i).trans (hs' i)
    rw [← ht,map_pow,character_pow,Units.val_pow_eq_pow_val]
    exact power_lift G.regularL hn (power_covariant hn hr (principalMinor_left_torus red F d ha s))
  intro u hu
  have he := (principalMinor_spec red F d a ha).upper u hu
  rw [← G.regular_inv]
  apply congrArg G.σ
  apply unipotent_lift G.regularL hu.2 hn
  simpa only [one_smul] using power_covariant hn hr (c := 1) (he.trans (one_smul K f).symm)

end
end PhaseTwo.DerivedCover

