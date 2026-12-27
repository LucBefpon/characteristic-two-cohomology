import RealizationTransportOpposite
import RealizationPinUniqueness
import RealizationFormLine

/-! # Comparing two realizations of a fixed source

Over the same algebraically closed field, *any* pair of matches yields
one group-scheme isomorphism carrying both Borels and realizing the
prescribed torus map. It identifies all weight spaces. It compares
every pair of simple rational modules and all nondegenerate invariant
forms on them. Prescribing the positive simple pins gives uniqueness.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E')
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C]
include red

theorem pinned_comparison (P : Pins E) (P' : Pins E') : ∃! i : H.Isomorphism H',
    (∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t)) ∧
    (∀ (j : Construction.Node d) z, i.hom.point ((pinAt e P j).plus.u z) =
      (pinAt e' P' j).plus.u z) :=
  pinned_unique e P e' P' (e.targetGeometry red) (e'.targetGeometry red)

theorem matched_comparison : ∃ i : H.Isomorphism H',
    (∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t)) ∧
    (∀ x : H.Point L, x ∈ D.plus ↔ i.hom.point x ∈ D'.plus) ∧
    (∀ x : H.Point L, x ∈ D.minus ↔ i.hom.point x ∈ D'.minus) ∧
    (∀ {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N) (a : F.P),
      E.weights.eig (W.pullAlong i.hom).onPoints (e.wt a) =
        E'.weights.eig W.onPoints (e'.wt a)) ∧
    (∀ {M : Type} [AddCommGroup M] [Module L M] {N : Type} [AddCommGroup N] [Module L N]
        (V : H.Representation M) (W : H'.Representation N) (v : M) (w : N) (a b : F.P),
      Highest E V (e.wt a) v → SimpleAction V.onPoints →
      Highest E' W (e'.wt b) w → SimpleAction W.onPoints →
      (a = b ↔ ∃ u : M ≃ₗ[L] N, V.Intertwines (W.pullAlong i.hom) u.toLinearMap)) ∧
    (∀ {M : Type} [AddCommGroup M] [Module L M] {N : Type} [AddCommGroup N] [Module L N]
        (V : H.Representation M) (W : H'.Representation N) (v : M) (w : N) (a : F.P),
      Highest E V (e.wt a) v → SimpleAction V.onPoints →
      Highest E' W (e'.wt a) w → SimpleAction W.onPoints →
      ∃! u : M ≃ₗ[L] N, V.Intertwines (W.pullAlong i.hom) u.toLinearMap ∧ u v = w ∧
        ∀ (Q : M →ₗ[L] Module.Dual L M) (S : N →ₗ[L] Module.Dual L N), Form V Q → Form W S →
          ∃! c : L, c ≠ 0 ∧ ∀ x y, S (u x) (u y) = c * Q x y) := by
  have g := e.targetGeometry red
  have g' := e'.targetGeometry red
  obtain ⟨P⟩ := g.pins
  obtain ⟨P'⟩ := g'.pins
  obtain ⟨i,⟨h,_⟩,_⟩ := pinned_comparison e e' red P P'
  have hl (x : H.Point L) : i.inv.point (i.hom.point x) = x :=
    congrArg (fun f : H.Hom H => f.point x) i.left
  have hk (t) : i.inv.point (D'.T.τ (torusMap e' t)) = D.T.τ (torusMap e t) := by
    rw [← h,hl]
  refine ⟨i,h,?_,?_,?_,?_,?_⟩
  · intro x
    refine ⟨map_plus e e' i.hom h g g',fun hx => ?_⟩
    have he := map_plus e' e i.inv hk g' g hx
    rwa [hl] at he
  · intro x
    refine ⟨map_minus e e' red i.hom h,fun hx => ?_⟩
    have he := map_minus e' e red i.inv hk hx
    rwa [hl] at he
  · intro N _ _ W
    exact pull_weight e e' W i h
  · intro M _ _ N _ _ V W v w a b hv hs hw ht
    exact same_weight e e' W i h V g hv hs ht hw
  intro M _ _ N _ _ V W v w a hv hs hw ht
  obtain ⟨u,⟨hu,he⟩,hh⟩ := normalized e e' W i h V g hv hs ht hw
  exact ⟨u,⟨hu,he,fun _ _ hQ hS => transport_form V g hv hs hQ W i.hom u hu hS⟩,
    fun t ht => hh t ⟨ht.1,ht.2.1⟩⟩

#check @pinned_comparison
#check @matched_comparison
#print axioms pinned_comparison
#print axioms matched_comparison
end PhaseTwo.Manuscript.Forms.Comparison
