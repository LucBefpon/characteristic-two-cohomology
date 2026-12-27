import PhaseTwo.ManuscriptEarlyElevenTransfer

/-! # The two displayed representatives of Proposition 11.8 -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

open CharTwo.Extension.WeylInvolutions
variable {S : Finset F.P}

def square (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) (hS : IsClosedRootSet d S)
    (e : P.FirstExt ≃ₐ[K] (subD p hp ht hS).H) (ha : a ∈ S) : P.FirstExt :=
  e.symm ((subD p hp ht hS).cls ⟨(cVar F S a ha)^2,cVar_sq_cycle p hp ht hS ha⟩)

/-- A vacuous sum is omitted. Singletons are nonzero spanning classes.
For a two-element basis the scalar relation is stated explicitly. -/
def Formula (ι : P.Hom G) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hS : IsClosedRootSet d S) (e : P.FirstExt ≃ₐ[K] (subD p hp ht hS).H)
    (a : F.P) : Prop :=
  let W := ExtSpace ι F 2 (2 • a)
  ((2 • a ∈ d.signedRoots ∨ mixedPairs S (2 • a) = ∅) →
    (∀ ha : a ∈ S, let x := square hp ht hS e ha
      x ≠ 0 ∧ W = Submodule.span K {x}) ∧
    (a ∉ S → W = ⊥)) ∧
  (2 • a ∉ d.signedRoots → (mixedPairs S (2 • a)).Nonempty →
    ∃ hc : (subD p hp ht hS).d (mixedSum F S (2 • a)) = 0,
    let y := e.symm ((subD p hp ht hS).cls ⟨mixedSum F S (2 • a),hc⟩)
    y ≠ 0 ∧ (a ∉ S → W = Submodule.span K {y}) ∧
    (∀ ha : a ∈ S, let x := square hp ht hS e ha
      (∀ r s : K, r • x + s • y = 0 → r = 0 ∧ s = 0) ∧
      W = Submodule.span K {x,y}))

theorem formula_of_weight (red : G.Reductive) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    (hc : ChevalleyNormalized p hp)
    (e : P.FirstExt ≃ₐ[K] (subD p hp ht hS).H) (hn : 2 • a ≠ 0)
    (hw : ∀ y, y ∈ ExtSpace ι F 2 (2 • a) ↔ e y ∈ Hqw p hp ht hS 2 (2 • a)) :
    Formula ι hp ht hS e a := by
  have he : ExtSpace ι F 2 (2 • a) = (Hqw p hp ht hS 2 (2 • a)).map e.symm.toLinearMap := by
    ext y
    rw [hw]
    exact ⟨fun h => ⟨e y,h,e.symm_apply_apply _⟩,fun ⟨z,hz,hy⟩ => by
      rw [← hy,AlgEquiv.toLinearMap_apply,AlgEquiv.apply_symm_apply];exact hz⟩
  obtain ⟨hr,hs,_⟩ := parabolic_degree_two_nonzero_weight_basis_unconditional red p hp ht hd hS hpos hn
  unfold Formula
  dsimp only
  rw [he]
  constructor
  · intro h
    by_cases ha : 2 • a ∈ d.signedRoots
    · exact ⟨fun hl => (noDouble_signed hp.support.signed hd (hS.subset hl) ha).elim,
        fun _ => by rw [hr ha,Submodule.map_bot]⟩
    obtain ⟨h₁,h₀⟩ := hs ha (h.resolve_left ha)
    refine ⟨fun hl => ?_,fun h' => by rw [h₀ h',Submodule.map_bot]⟩
    obtain ⟨hx,hb⟩ := h₁ hl
    exact ⟨e.symm.map_ne_zero_iff.mpr hx,by rw [hb,Submodule.map_span,Set.image_singleton];rfl⟩
  · intro ha hm
    obtain ⟨_,hz,_,hb⟩ := parabolic_degree_two_nonzero_weight_basis_chevalley red p hp ht hd hc hS hpos hn ha hm
    obtain ⟨hy,h₁,h₂⟩ := hb hz
    refine ⟨hz,e.symm.map_ne_zero_iff.mpr hy,fun hl => ?_,fun hl => ?_⟩
    · rw [h₁ hl,Submodule.map_span,Set.image_singleton]
      rfl
    obtain ⟨hi,hs⟩ := h₂ hl
    refine ⟨fun r s h => hi r s ?_,?_⟩
    · have hu := congrArg e h
      rw [map_add,map_smul,map_smul,map_zero,square,AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply] at hu
      exact hu
    · rw [hs,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
      rfl

end
end PhaseTwo.Manuscript.Parabolic
