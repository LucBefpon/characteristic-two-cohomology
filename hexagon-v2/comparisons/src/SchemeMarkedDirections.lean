import SchemeMarkedTheoremC
import PhaseTwo.OrbitFieldGradedLocalGenerated

/-!
# Embedded local cones on test algebras

A cone point gives its actual linear functional on the local cotangent
space. Test algebras may be in any universe. The same degree-one map
identifies both images on reduced tests. On general tests a precise
factorization condition retains the nonreduced information.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Multiplicity PhaseTwo.Cone IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 850000

universe u
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {D : Type u} [CommRing D] [Algebra K D]

def direction [IsLocalRing R] (p : Tangent (maximalIdeal R) →ₐ[K] D) :
    CotangentSpace R →ₗ[K] D :=
  p.toLinearMap.comp ((piece K (maximalIdeal R) 1).subtype.comp
    (cotangentPiece K (maximalIdeal R)).toLinearMap)

theorem direction_apply [IsLocalRing R] (p : Tangent (maximalIdeal R) →ₐ[K] D)
    (w : CotangentSpace R) :
    direction p w = p (cotangentPiece K (maximalIdeal R) w).val := rfl

theorem direction_injective (x : R →ₐ[K] K) :
    Function.Injective (direction (K := K) (R := Stalk x) (D := D)) := by
  intro p q he
  let A := AlgHom.equalizer (p.comp (coneAt x).toAlgHom) (q.comp (coneAt x).toAlgHom)
  have hA : A = ⊤ := by
    apply PhaseTwo.OrbitFieldGradedLocal.generated x
    intro z hz
    change p (coneAt x z) = q (coneAt x z)
    let w : piece K (RingHom.ker x) 1 := ⟨z, hz⟩
    rw [show z = w.val from rfl, coneAt_first]
    exact LinearMap.congr_fun he (localFirst x w)
  apply AlgHom.ext
  intro z
  obtain ⟨b, rfl⟩ := (coneAt x).surjective z
  exact (show b ∈ A by rw [hA]; trivial)

section Tests
variable {m : Ideal R} {n : Ideal S} {f : Tangent m →ₐ[K] Tangent n}

theorem cone_test_iff (h : Comparison f) (p : Tangent m →ₐ[K] D) :
    (∃! q : Tangent n →ₐ[K] D, q.comp f = p) ↔
      ∀ a : Tangent m, a ^ 2 = 0 → p a = 0 := by
  constructor
  · rintro ⟨q, rfl, _⟩ a ha
    rw [AlgHom.comp_apply, (h.zero a).mpr ha, map_zero]
  · intro hp
    have hk : RingHom.ker f ≤ RingHom.ker p := fun a ha => hp a (h.kernel a ha)
    let q := AlgHom.liftOfSurjective f h.surjective p hk
    have hq : q.comp f = p := AlgHom.liftOfSurjective_comp f h.surjective p hk
    refine ⟨q, hq, ?_⟩
    intro r hr
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := h.surjective z
    exact DFunLike.congr_fun (hr.trans hq.symm) a

theorem cone_test_bijective [IsReduced D] (h : Comparison f) :
    Function.Bijective (fun q : Tangent n →ₐ[K] D => q.comp f) := by
  have lift (p : Tangent m →ₐ[K] D) : ∃! q : Tangent n →ₐ[K] D, q.comp f = p :=
    (cone_test_iff h p).mpr fun a ha => IsReduced.eq_zero _ ⟨2, by rw [← map_pow, ha, map_zero]⟩
  exact ⟨fun q r he => (lift (r.comp f)).unique he rfl, fun p => (lift p).exists⟩

end Tests

/-- The embedded comparison over arbitrary test algebras. -/
abbrev EmbeddedDirections (K B C : Type) [Field K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [IsLocalRing B] [IsLocalRing C] : Prop :=
    ∃ (f : Tangent (maximalIdeal B) →ₐ[K] Tangent (maximalIdeal C))
      (e : CotangentSpace B ≃ₗ[K] CotangentSpace C), Comparison f ∧
      ∀ (D : Type u) [CommRing D] [Algebra K D],
        Function.Injective (direction (K := K) (R := B) (D := D)) ∧
        Function.Injective (direction (K := K) (R := C) (D := D)) ∧
        (∀ q : Tangent (maximalIdeal C) →ₐ[K] D,
          direction (q.comp f) = (direction q).comp e.toLinearMap) ∧
        (IsReduced D → Function.Bijective (fun q : Tangent (maximalIdeal C) →ₐ[K] D =>
          q.comp f))

theorem directions_of_localCones {c : R →ₐ[K] K} {l : S →ₐ[K] K}
    (h₀ : LocalCones K (Stalk c) (Stalk l)) :
    EmbeddedDirections.{u} K (Stalk c) (Stalk l) := by
  obtain ⟨f, h, _, _, _, e, he⟩ := h₀
  refine ⟨f, e, h, ?_⟩
  intro D _ _
  refine ⟨direction_injective c, direction_injective l, ?_, fun _ => cone_test_bijective h⟩
  intro q
  apply LinearMap.ext
  intro w
  exact congrArg q (congrArg Subtype.val (he w))

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A}

/-- The same linear change of tangent coordinates identifies the embedded
reduced cones over every reduced test algebra. No choice of bases is needed. -/
theorem theoremC_directions (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q) :
    EmbeddedDirections.{u} K (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal) := by
  obtain ⟨c, l, _, rfl, rfl, _, _⟩ := recover_marks red x P Q hc hp
  obtain ⟨_, _, _, _, _, h₀, _⟩ := theoremC_closed red x (primeOf c) (primeOf l) hc hp
  exact directions_of_localCones (c := c) (l := l) h₀

end
end SchemeMarked

#print axioms SchemeMarked.direction_injective
#print axioms SchemeMarked.cone_test_iff
#print axioms SchemeMarked.cone_test_bijective
#print axioms SchemeMarked.theoremC_directions
