import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Partial automorphisms as subrings of the square

The two projections are injective and have the same image. Maximal
elements will allow arbitrary transcendental comparison fields without
a choice of an algebraic closure inside them.
-/
namespace PhaseTwo.AutoLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {L : Type} [Field L] {S : Subring (L × L)}

structure Graph (S : Subring (L × L)) : Prop where
  zero : ∀ p ∈ S, p.1 = 0 ↔ p.2 = 0
  forward : ∀ p ∈ S, ∃ q ∈ S, q.1 = p.2
  backward : ∀ p ∈ S, ∃ q ∈ S, q.2 = p.1

theorem Graph.of_chain {C : Set (Subring (L × L))} (h : IsChain (· ≤ ·) C)
    (hn : C.Nonempty) (hc : ∀ s ∈ C, Graph s) : Graph (sSup C) := by
  have hm := @Subring.mem_sSup_of_directedOn _ _ C hn h.directedOn
  constructor
  · intro p hp
    obtain ⟨s,hs,hp⟩ := hm.mp hp
    exact (hc s hs).zero p hp
  · intro p hp
    obtain ⟨s,hs,hp⟩ := hm.mp hp
    obtain ⟨q,hq,he⟩ := (hc s hs).forward p hp
    exact ⟨q,hm.mpr ⟨s,hs,hq⟩,he⟩
  intro p hp
  obtain ⟨s,hs,hp⟩ := hm.mp hp
  obtain ⟨q,hq,he⟩ := (hc s hs).backward p hp
  exact ⟨q,hm.mpr ⟨s,hs,hq⟩,he⟩

theorem Graph.maximal (h : Graph S) :
    ∃ R : Subring (L × L), S ≤ R ∧ Maximal Graph R := by
  refine zorn_le_nonempty₀ {s : Subring (L × L) | Graph s} ?_ S h
  intro C hc h y hy
  exact ⟨sSup C,Graph.of_chain h ⟨y,hy⟩ (fun _ hs => hc hs),fun _ hz => le_sSup hz⟩

section
variable {B : Type} [CommRing B] (j : B →+* L) (σ : B ≃+* B)

def relation : Subring (L × L) := (j.prod (j.comp σ.toRingHom)).range

theorem mem_relation (p : L × L) :
    p ∈ relation j σ ↔ ∃ b, (j b,j (σ b)) = p := Iff.rfl

theorem graph_relation (hj : Function.Injective j) : Graph (relation j σ) where
  zero := by
    rintro _ ⟨b,rfl⟩
    change j b = 0 ↔ j (σ b) = 0
    rw [← map_zero j,hj.eq_iff,hj.eq_iff]
    exact (map_eq_zero_iff σ σ.injective).symm
  forward := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,⟨σ b,rfl⟩,rfl⟩
  backward := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,⟨σ.symm b,rfl⟩,congrArg j (σ.apply_symm_apply b)⟩

end
end
end PhaseTwo.AutoLift
