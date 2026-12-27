import PhaseTwo.RepAuxiliary

/-!
# A moving Levi for the original normalizer

The defining torus now has all the fixed points of the normalizer on
the ambient maximal torus. The chamber chosen inside its centralizer
retains the positive roots of the original flag.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

theorem fixed_position (red : G.Reductive) (d : F.Data)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hπ : ∀ a : F.P, π a = 0 ↔ w a = -a)
    (hm : n ∈ (subtorus F.T hs).central ⊤) :
    let H := (subtorus F.T hs).central ⊤
    ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl H) dL e w ∧
      FL.Implements (Hull.member H hm) dL.w₀.toLinearMap := by
  intro H
  have redL := central_reductive red d hs
  let ht : F.T.τ.range ≤ H := torus_subcentral F.T hs
  let T := Hull.torus H F.T ht
  have hmax : T.Maximal := inherited_maximal red d ht
  obtain ⟨P,N,hP,hN,he,hpos⟩ := inherited_chamber redL T hmax (inherited_regular red d ht)
  let J : (Hull.scheme H).Flag := ⟨F.rank,T,hmax,P,N,hP,hN,he⟩
  obtain ⟨b⟩ := J.data_exists redL
  have hsign (a : F.P) : a ∈ b.signedRoots ↔ a ∈ d.signedRoots ∧ w a = -a := by
    rw [b.signed_roots redL]
    refine (subcentral_weights red d hs a).trans ?_
    rw [hπ]
  have hneg (a) (ha : a ∈ b.signedRoots) : w a = -a := ((hsign _).mp ha).2
  have himp : J.Implements (Hull.member H hm) w.toLinearMap := inherited_implementation ht hm hn
  have hl : J.Longest w := (b.longest_iff_signs redL w).mpr
    ⟨⟨_,himp⟩,fun a ha => by
      rw [hneg a ((b.mem_signedRoots _).mpr (.inl ha)),neg_neg]
      exact ha⟩
  have hw₀ : b.w₀ = w := Longest.unique redL b.longest hl
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hsub (a) (ha : a ∈ b.roots) : a ∈ d.roots := by
    have h₁ := ((hsign a).mp ((b.mem_signedRoots _).mpr (.inl ha))).1
    obtain ⟨hi,v,hv,hne,hw'⟩ := (b.positive _).mp ha
    exact rank.support.positive_iff.mpr ⟨h₁,hpos _ hi _ hv hne hw'⟩
  have heq (a : F.P) : a ∈ b.roots ↔ a ∈ d.roots ∧ w a = -a := by
    refine ⟨fun ha => ⟨hsub _ ha,hneg _ ((b.mem_signedRoots _).mpr (.inl ha))⟩,?_⟩
    rintro ⟨ha,hwa⟩
    have h := (hsign _).mpr ⟨(d.mem_signedRoots _).mpr (.inl ha),hwa⟩
    rcases (b.mem_signedRoots _).mp h with h'|h'
    · exact h'
    have h₁ := rank.support.positive _ ha
    have h₂ := rank.support.positive _ (hsub _ h')
    rw [height,neg_pair] at h₂
    rw [height] at h₁
    omega
  refine ⟨J,b,LinearEquiv.refl ℤ F.P,⟨?_,heq,hsign,?_,?_⟩,?_⟩
  · intro t
    have he' : pullPoints K (LinearEquiv.refl ℤ F.P).symm.toLinearMap t = t :=
      funext fun i => character_unit t i
    rw [he']
    rfl
  · intro i
    rw [hw₀]
    rfl
  · rw [hw₀]
    exact hneg
  rw [hw₀]
  exact himp

theorem moving_data (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) :
    let H := moving_group F n
    (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      ∃ (hm : n ∈ H) (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w ∧
        FL.Implements (Hull.member H hm) dL.w₀.toLinearMap := by
  obtain ⟨s,π,hs,hπ,hτ⟩ := fixed_quotient hn (action_involutive hn hi)
  have he : moving_group F n = (subtorus F.T hs).central ⊤ := by
    rw [moving_group,← hτ,Torus.central_top]
  rw [he]
  have hm := normalized_moving red d hs hn (action_involutive hn hi) hπ
  exact ⟨central_reductive red d hs,central_isLevi _,torus_subcentral F.T hs,hm,
    fixed_position red d hs hn hπ hm⟩


end PhaseTwo.Rep
