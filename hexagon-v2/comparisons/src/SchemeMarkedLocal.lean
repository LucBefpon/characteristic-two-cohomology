import SchemeMarkedCotangent
import PhaseTwo.ManuscriptEarlyLocalLocalized

/-!
# Rational cotangent spaces on the local ring

The local ring is literally the localization of the coordinate ring at
the kernel of the mark. We use the release's maps of germs and its
localization lifting theorem to compare mathlib cotangents.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.AffineGroup.OrbitRank PhaseTwo.Multiplicity
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open IsLocalRing Module
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

local instance markPrime (x : R →ₐ[K] K) : (RingHom.ker x).IsPrime :=
  RingHom.ker_isPrime x

abbrev Stalk (x : R →ₐ[K] K) := Localization.AtPrime (RingHom.ker x)

variable (x : R →ₐ[K] K)

theorem eval_ker : RingHom.ker (Germ.eval x) = maximalIdeal (Stalk x) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (point_surj (Germ.eval x)))

/-- An actual residue-field identification, including for non-domain algebras. -/
theorem residue_bijective : Function.Bijective (algebraMap K (ResidueField (Stalk x))) := by
  refine ⟨(algebraMap K _).injective, ?_⟩
  intro t
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective t
  refine ⟨Germ.eval x a, Eq.symm ?_⟩
  apply (Ideal.Quotient.eq (I := maximalIdeal (Stalk x))).mpr
  rw [← eval_ker, RingHom.mem_ker, map_sub, (Germ.eval x).commutes,
    Algebra.algebraMap_self_apply, sub_self]

theorem eta_power (q : ℕ) (a : R) :
    η x a ∈ maximalIdeal (Stalk x) ^ q ↔ a ∈ (RingHom.ker x) ^ q := by
  have h := (Formal.localArrow x).jet.power_iff q a
  rw [(Formal.localArrow x).point, eval_ker] at h
  exact h

theorem eta_le : RingHom.ker x ≤ (maximalIdeal (Stalk x)).comap (η x) := by
  intro a ha
  change η x a ∈ maximalIdeal (Stalk x)
  rw [← eval_ker, RingHom.mem_ker, eval_η]
  exact ha

theorem eta_cotangent_bijective :
    Function.Bijective (Ideal.mapCotangent _ _ (η x) (eta_le x)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective z
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hz
    exact ((RingHom.ker x).toCotangent_eq_zero a).mpr ((eta_power x 2 _).mp hz)
  · intro z
    let n := maximalIdeal (Stalk x)
    obtain ⟨b, rfl⟩ := n.toCotangent_surjective z
    obtain ⟨a, ha⟩ := (Formal.localArrow x).jet.approximate 1 b.val
    rw [eval_ker] at ha
    have hb : η x a ∈ n := by
      have h := n.add_mem (Ideal.pow_le_self two_ne_zero ha) b.property
      change η x a - b.val + b.val ∈ n at h
      rwa [sub_add_cancel] at h
    have hm : a ∈ RingHom.ker x := by
      have h := eta_power x 1 a
      rw [pow_one, pow_one] at h
      exact h.mp hb
    refine ⟨(RingHom.ker x).toCotangent ⟨a, hm⟩, ?_⟩
    rw [Ideal.mapCotangent_toCotangent]
    exact n.toCotangent_eq.mpr ha

/-- The isomorphism is the map induced by the localization itself. -/
def localCotangent : (RingHom.ker x).Cotangent ≃ₗ[K] CotangentSpace (Stalk x) :=
  LinearEquiv.ofBijective _ (eta_cotangent_bijective x)

theorem localCotangent_class (a : RingHom.ker x) :
    localCotangent x ((RingHom.ker x).toCotangent a) =
      (maximalIdeal (Stalk x)).toCotangent ⟨η x a.val, eta_le x a.property⟩ := rfl

def localFirst : piece K (RingHom.ker x) 1 ≃ₗ[K] CotangentSpace (Stalk x) :=
  (cotangentPiece K (RingHom.ker x)).symm.trans (localCotangent x)

def localDual : tangentSpace x ≃ₗ[K] Module.Dual K (CotangentSpace (Stalk x)) :=
  (affineDual x).trans (localCotangent x).symm.dualMap

theorem localDual_class (v : tangentSpace x) (a : RingHom.ker x) :
    localDual x v ((maximalIdeal (Stalk x)).toCotangent ⟨η x a.val, eta_le x a.property⟩) =
      v.val a.val := by
  rw [← localCotangent_class, localDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, affineDual_class]

theorem map_le (f : R →ₐ[K] S) (y : S →ₐ[K] K) :
    maximalIdeal (Stalk (y.comp f)) ≤
      (maximalIdeal (Stalk y)).comap (germMap f (q := y) rfl) := by
  intro a ha
  rw [Ideal.mem_comap, ← eval_ker y, RingHom.mem_ker, germMap_eval]
  exact show Germ.eval (y.comp f) a = 0 from by
    rw [← RingHom.mem_ker, eval_ker]
    exact ha

/-- The affine differential used in C is the dual of the induced local cotangent map. -/
theorem differential_natural (f : R →ₐ[K] S) (y : S →ₐ[K] K) (v : tangentSpace y) :
    localDual (y.comp f) (differential f y v) =
      (localDual y v).comp (Ideal.mapCotangent _ _ (germMap f (q := y) rfl) (map_le f y)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨b, rfl⟩ := (localCotangent (y.comp f)).surjective z
  obtain ⟨a, rfl⟩ := (RingHom.ker (y.comp f)).toCotangent_surjective b
  rw [localCotangent_class, localDual_class, differential_apply,
    LinearMap.comp_apply, Ideal.mapCotangent_toCotangent]
  let t : RingHom.ker y := ⟨f a.val, a.property⟩
  have he : (⟨germMap f (q := y) rfl (η (y.comp f) a.val),
      map_le f y (eta_le (y.comp f) a.property)⟩ : maximalIdeal (Stalk y)) =
      ⟨η y t.val, eta_le y t.property⟩ := Subtype.ext (germMap_base f rfl _)
  rw [he, localDual_class]

theorem residue_dimension :
    finrank (ResidueField (Stalk x)) (CotangentSpace (Stalk x)) =
      finrank K (CotangentSpace (Stalk x)) := by
  let := IsScalarTower.to₁₃₄ K (Stalk x) (ResidueField (Stalk x)) (CotangentSpace (Stalk x))
  have h := finrank_mul_finrank K (ResidueField (Stalk x)) (CotangentSpace (Stalk x))
  rwa [finrank_of_bijective_algebraMap (residue_bijective x), one_mul] at h

variable [Algebra.FiniteType K R]

theorem tangent_dimension :
    finrank K (tangentSpace x) =
      finrank (ResidueField (Stalk x)) (CotangentSpace (Stalk x)) := by
  rw [residue_dimension, ← (localFirst x).finrank_eq]
  exact (PhaseTwo.Cone.first_rank x).symm

/-- Embedding dimension computed by the minimal number of local generators. -/
theorem tangent_generators :
    finrank K (tangentSpace x) = (maximalIdeal (Stalk x)).spanFinrank := by
  let := Algebra.FiniteType.isNoetherianRing K R
  rw [tangent_dimension]
  exact congrArg Cardinal.toNat
    (IsLocalRing.rank_cotangentSpace_eq_spanrank_maximalIdeal (R := Stalk x))

end
end SchemeMarked

#print axioms SchemeMarked.residue_bijective
#print axioms SchemeMarked.localCotangent
#print axioms SchemeMarked.localDual
#print axioms SchemeMarked.differential_natural
#print axioms SchemeMarked.tangent_dimension
#print axioms SchemeMarked.tangent_generators
