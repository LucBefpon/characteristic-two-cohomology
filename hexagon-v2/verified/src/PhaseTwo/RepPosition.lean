import PhaseTwo.RepOrder
import PhaseTwo.RepRoots

/-!
# Position of the Levi and its longest element

The Levi has the full ambient torus. Its positives are the ambient
positive roots negated by w. Its longest element is the restriction of
w on the identified lattice and negates its entire signed root system.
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

open CharTwo.AstraSprint.Levi

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {FL : L.Flag}

structure RootPosition (d : F.Data) (ι : L.Hom G) (dL : FL.Data)
    (e : FL.P ≃ₗ[ℤ] F.P) (w : F.P ≃ₗ[ℤ] F.P) : Prop where
  «matches» : Matches ι e
  positive : ∀ a, a ∈ dL.roots ↔ e a ∈ d.roots ∧ w (e a) = -(e a)
  signed : ∀ a, a ∈ dL.signedRoots ↔ e a ∈ d.signedRoots ∧ w (e a) = -(e a)
  longest : ∀ i, e (dL.w₀ i) = w (e i)
  negative : ∀ a ∈ dL.signedRoots, dL.w₀ a = -a

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem standard_signs (hs : d.RootSupport) {μ : F.Y} (hd : DominantCochar d μ)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : Preserves w μ) (ho : OppositeOn d μ w) :
    ∀ a ∈ d.roots, w a ∈ d.roots ∨ w a = -a := by
  intro a ha
  rcases moved_root hs ha hn with h|h
  · exact Or.inl h
  exact Or.inr (ho _ ((d.mem_signedRoots _).mpr (.inl ha)) (descent_perpendicular hd hw ha h))

theorem central_position (red : G.Reductive) (d : F.Data)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    {μ : F.Y} (hπ : ∀ a, π a = 0 ↔ Lattice.pair a μ = 0)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : Preserves w μ) (ho : OppositeOn d μ w)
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
    exact and_congr_right fun ha => (negated_iff hw ho ha).symm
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

end PhaseTwo.Rep
