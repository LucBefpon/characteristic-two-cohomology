import PhaseTwo.ManuscriptEmbeddingChartCramer

/-!
# An algebraic choice on a line determined by equations
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {v : G.Point K → V} {w : G.Point K → W}
open Module

variable [FiniteDimensional K V]

theorem regular_section {B : G.Point K → V →ₗ[K] W}
    (hb : ∀ v, Lift.Regular (fun g => B g v))
    (x : V) (hx : x ≠ 0) (hx₀ : B 1 x = 0)
    (hk : ∀ z, B 1 z = 0 → ∃ k : K, z = k • x)
    (u : G.Point K → V) (hu : ∀ g, u g ≠ 0) (he : ∀ g, B g (u g) = 0) :
    ∃ z : G.Point K → V, Lift.Regular z ∧ z 1 = x ∧ ∀ g, ∃ k : K, z g = k • u g := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hx
  let D := fun g => (B g).prod l
  have hi : LinearMap.ker (D 1) = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h₁ : B 1 z = 0 := congrArg Prod.fst hz
    have h₂ : l z = 0 := congrArg Prod.snd hz
    obtain ⟨k,rfl⟩ := hk z h₁
    rw [map_smul,hl,smul_eq_mul,mul_one] at h₂
    rw [h₂,zero_smul]
  obtain ⟨p,hp⟩ := (D 1).exists_leftInverse_of_injective hi
  let P := fun g => p.comp (D g)
  have hr : Lift.Regular P := by
    apply operator_regular
    intro t
    have hv := (hb t).map (LinearMap.inl K W K)
    have hw := add_fun hv (const_fun (0,l t))
    have hq : (fun g => P g t) =
        (fun g => p ((LinearMap.inl K W K) (B g t) + (0,l t))) := by
      funext g
      simp [P,D]
    rw [hq]
    exact hw.map p
  have hP (g : G.Point K) : ∃ c : K, P g (u g) = c • x := by
    refine ⟨l (u g),?_⟩
    have hd : D g (u g) = l (u g) • D 1 x := by simp [D,he,hx₀,hl]
    rw [show P g = _ from rfl,LinearMap.comp_apply,hd,map_smul,← LinearMap.comp_apply,hp,
      LinearMap.id_apply]
  exact projective_vector (finBasis K V) x hr hp u hu hP

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
