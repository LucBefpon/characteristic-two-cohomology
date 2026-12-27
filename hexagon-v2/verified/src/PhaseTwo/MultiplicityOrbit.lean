import PhaseTwo.MultiplicityDegree
import PhaseTwo.MultiplicityNormal

/-!
# The tangent ring of each paired group closure is generically reduced

More precisely, it is reduced over every normal point of the paired
Lie closure. This includes the generic point without any normality
hypothesis on the closure itself.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem tangent_kill (red : G.Reductive) (x : Null G) :
    ∀ a, tangentMap red x a = 0 → ∃ u, tangentMap red x u ≠ 0 ∧ u * a = 0 := by
  let := coord_domain red x
  let := group_domain red x
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K (GroupCoord red x) :=
    Algebra.FiniteType.of_surjective _ (group_model red x).onto
  exact generic_kill (nZ (groupIdeal red x)) (groupRing red x) (lieRing red x)
    (fun s => AlgebraAction.squares_le (groupAction red x) (sq_mem K s))
    (fun s => AlgebraAction.squares_le (lieAct red x) (sq_mem K s))
    (tangentMap red x) (tangentMap_surj red x) (actualSymbols red x)
    (actualSymbols_val red x) (paired_degree red x)

theorem tangent_normal_kill (red : G.Reductive) (x : Null G)
    (M : Submonoid (Coord x.property)) (hle : M ≤ nonZeroDivisors (Coord x.property))
    (hn : IsIntegrallyClosed (Localization M)) :
    ∀ a, tangentMap red x a = 0 → ∃ u, tangentMap red x u ∈ M ∧ u * a = 0 := by
  let := coord_domain red x
  let := group_domain red x
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K (GroupCoord red x) :=
    Algebra.FiniteType.of_surjective _ (group_model red x).onto
  let := Function.Injective.isDomain (actualSymbols red x) (actualSymbols red x).injective
  exact normal_kill (nZ (groupIdeal red x)) (groupRing red x)
    (fun s => AlgebraAction.squares_le (groupAction red x) (sq_mem K s))
    (tangentMap red x) (tangentMap_surj red x) (tangent_kill red x) M hle hn

theorem tangent_reduced_normal (red : G.Reductive) (x : Null G)
    (p : Ideal (Coord x.property)) [p.IsPrime]
    (hn : IsIntegrallyClosed (Localization.AtPrime p)) :
    IsReduced (Localization.AtPrime (p.comap (tangentMap red x).toRingHom)) := by
  let := coord_domain red x
  have hle : p.primeCompl ≤ nonZeroDivisors (Coord x.property) :=
    fun _ h => mem_nonZeroDivisors_of_ne_zero fun h0 => h (h0.symm ▸ p.zero_mem)
  exact reduced_at_of_kill (tangentMap red x).toRingHom p
    (tangent_normal_kill red x p.primeCompl hle hn)

theorem tangent_generic_reduced (red : G.Reductive) (x : Null G) :
    letI := coord_domain red x
    IsReduced (Localization.AtPrime
      ((⊥ : Ideal (Coord x.property)).comap (tangentMap red x).toRingHom)) := by
  let := coord_domain red x
  exact reduced_at_of_kill (tangentMap red x).toRingHom ⊥ (tangent_kill red x)

theorem tangent_injective_of_normal (red : G.Reductive) (x : Null G)
    (hn : IsIntegrallyClosed (Coord x.property)) : Function.Injective (tangentMap red x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let M : Submonoid (Coord x.property) := ⊥
  have hloc : IsIntegrallyClosed (Localization M) :=
    IsIntegrallyClosed.of_equiv (IsLocalization.atUnits (Coord x.property) M
      (S := Localization M) bot_le).toRingEquiv
  obtain ⟨u,hu,hua⟩ := tangent_normal_kill red x M bot_le hloc a ha
  have hnil : IsNilpotent (u-1) := by
    refine ⟨2,(tangentMap_zero red x _).mp ?_⟩
    rw [map_sub,map_one,show tangentMap red x u = 1 from hu,sub_self]
  have hunit : IsUnit u := by simpa using hnil.isUnit_one_add
  exact hunit.mul_left_cancel (hua.trans (mul_zero _).symm)

def tangent_iso_of_normal (red : G.Reductive) (x : Null G)
    (hn : IsIntegrallyClosed (Coord x.property)) :
    tangent red x ≃ₐ[K] Coord x.property :=
  AlgEquiv.ofBijective (tangentMap red x)
    ⟨tangent_injective_of_normal red x hn,tangentMap_surj red x⟩

end
end PhaseTwo.Multiplicity
