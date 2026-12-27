import PhaseTwo.HeightImageConnected

/-! # Strict surjections and the leading map for an integer filtration -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Increasing K R} {V : Increasing K S} {f : R →ₐ[K] S}
    (p : U.Preserves V f)

def StrictOnto (U : Increasing K R) (V : Increasing K S) (f : R →ₐ[K] S) : Prop :=
  ∀ m, (U.space m).map f.toLinearMap = V.space m

theorem strict_iff_rees : StrictOnto U V f ↔ Function.Surjective p.reesMap := by
  constructor
  · intro hs y
    induction y using V.toIndexedAlgebra.induction with
    | zero => exact ⟨0,map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add _ _ _⟩
    | hom m x =>
      obtain ⟨a,ha,he⟩ := (hs m).ge x.property
      refine ⟨U.toIndexedAlgebra.incl m ⟨a,ha⟩,?_⟩
      rw [p.reesMap_incl]
      exact congrArg _ (Subtype.ext he)
  intro hs m
  refine le_antisymm (by rintro _ ⟨a,ha,rfl⟩; exact p m a ha) ?_
  intro y hy
  obtain ⟨x,hx⟩ := hs (V.toIndexedAlgebra.incl m ⟨y,hy⟩)
  refine ⟨x.val.coeff m,x.property m,?_⟩
  change f (x.val.coeff m) = y
  rw [← p.coeff,hx]
  exact congrArg Subtype.val (V.toIndexedAlgebra.component_incl m ⟨y,hy⟩)

theorem strict_iff_gr (hn : ∀ m < (0 : ℤ), V.space m = ⊥) :
    StrictOnto U V f ↔ Function.Surjective p.grMap := by
  constructor
  · intro hs y
    induction y using V.induction with
    | zero => exact ⟨0,map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add _ _ _⟩
    | hom m x =>
      obtain ⟨a,ha,he⟩ := (hs m).ge x.property
      refine ⟨U.term m ⟨a,ha⟩,?_⟩
      rw [p.grMap_term]
      exact congrArg _ (Subtype.ext he)
  intro hs m
  refine le_antisymm (by rintro _ ⟨a,ha,rfl⟩; exact p m a ha) ?_
  suffices hv : ∀ n : ℕ, ∀ l : ℤ, l < n → V.space l ≤ (U.space l).map f.toLinearMap from
    hv (m.toNat+1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [hn l (by omega)]
    exact bot_le
  | succ n ih =>
    intro l hl y hy
    obtain ⟨z,hz⟩ := hs (V.term l ⟨y,hy⟩)
    obtain ⟨a,rfl⟩ := U.proj_surjective z
    let x := U.toIndexedAlgebra.component l a
    have he : p.grMap (U.term l x) = V.term l ⟨y,hy⟩ := by
      change p.grMap (U.component l (U.proj a)) = _
      rw [p.grMap_component,hz,V.component_term]
    rw [p.grMap_term,V.term_eq_iff] at he
    obtain ⟨t,ht,ht'⟩ := ih (l-1) (by omega) he
    refine ⟨x.val-t,Submodule.sub_mem _ x.property (U.mono (show l-1 ≤ l by omega) ht),?_⟩
    change f t = f x.val - y at ht'
    change f (x.val-t) = y
    rw [map_sub,ht',sub_sub_cancel]

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {C : Type} [CommRing C] [Algebra L C]
    {W : Increasing L C} {j : R →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}

theorem negative (b : Base U W j)
    (h : ∀ m, (d.heightFiltration X).space m = Untwist.sub (W.space m))
    (E : d.HeightIso X) : ∀ m < (0 : ℤ), U.space m = ⊥ := by
  intro m hm
  apply bot_unique
  intro x hx
  have he : Untwist.of L C (j x) ∈ d.W X.rep m := convert_mem h ⟨_,b.mem m hx⟩
  rw [E.W_negative hm,Submodule.mem_bot] at he
  exact (Submodule.mem_bot K).mpr (b.scalar.injective
    (((Untwist.of L C).injective (he.trans (map_zero _).symm)).trans (map_zero _).symm))


end
end PhaseTwo.HeightImage
