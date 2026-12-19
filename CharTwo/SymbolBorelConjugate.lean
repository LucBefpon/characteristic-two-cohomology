import CharTwo.SymbolLineOrbit
import CharTwo.SymbolNeutral

/-!
# Existence and conjugacy of Borel subgroups

The identity component of the stabilizer of a line in the closed
projective flag orbit is solvable. Every connected solvable subgroup
fixes such a line. If a connected solvable subgroup contains an
identity component of this form then the inclusion between the two
conjugate components must be equality. This proves maximality.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {B C : Subgroup (G.Point K)} {π : Action K (G.Point K) V} {D : Set V} {x : V}

namespace LineOrbit
variable (h : LineOrbit π D)
include h

theorem fixed (hb : G.SolvableConnected B) :
    ∃ x ∈ D, x ≠ 0 ∧ B ≤ Projective.line π x := by
  let := h.finite
  obtain ⟨x,hx,hn,he⟩ := hb.fixed h.regular h.cone
  exact ⟨x,hx,hn,fun _ hg => he _ hg⟩

theorem into (hx : x ∈ D) (hn : x ≠ 0) (hb : G.SolvableConnected B) :
    ∃ g : G.Point K, ∀ b ∈ B, g⁻¹*b*g ∈ neutral (Projective.line π x) := by
  obtain ⟨y,hy,hm,he⟩ := h.fixed hb
  obtain ⟨g,c,hg⟩ := h.transitive x hx hn y hy hm
  have ht : ∀ b ∈ B, (conjugate g).point b ∈ Projective.line π x :=
    fun b hb' => by rw [conjugate_at];exact (Projective.line_conjugate hm hg b).mp (he hb')
  exact ⟨g,fun b hb' => by rw [← conjugate_at];exact hb.2.1.into_neutral _ ht b hb'⟩

theorem borel (hx : x ∈ D) (hn : x ≠ 0) : G.Borel (neutral (Projective.line π x)) := by
  have hs := neutral_solvable (h.regular.line_closed hn) (h.solvable x hx hn)
  refine ⟨hs,fun C hc hle => le_antisymm ?_ hle⟩
  obtain ⟨g,hg⟩ := h.into hx hn hc
  have hk := hs.1.inverse_conjugate (g := g) (fun z hz => hg z (hle hz))
  intro b hb
  have hh := hk _ (hg b hb)
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at hh
  exact hh

theorem conjugacy (hb : G.Borel B) (hc : G.Borel C) :
    ∃ g : G.Point K, ∀ b, b ∈ B ↔ g⁻¹*b*g ∈ C := by
  obtain ⟨x,hx,hn,he⟩ := h.fixed hc.1
  obtain ⟨g,hg⟩ := h.into hx hn hb.1
  rw [hc.neutral_eq (h.regular.line_closed hn) (h.solvable x hx hn) he] at hg
  have hle : B ≤ C.comap (conjugate g).point := fun b h' => by
    rw [Subgroup.mem_comap,conjugate_at]
    exact hg _ h'
  have hEq := hb.2 _ (hc.1.conjugated g) hle
  exact ⟨g,fun b => by rw [← hEq,Subgroup.mem_comap,conjugate_at]⟩

end LineOrbit

variable [IsDomain A]

theorem SolvableConnected.in_borel (h : G.SolvableConnected B) :
    ∃ C, G.Borel C ∧ B ≤ C := by
  obtain ⟨V,_,_,π,D,hD⟩ := G.lineOrbit_exists
  obtain ⟨x,hx,hn,he⟩ := hD.fixed h
  exact ⟨_,hD.borel hx hn,subset_neutral he h.2.1 B.one_mem⟩

theorem borel_exists (G : AffineGroup K A) : ∃ B, G.Borel B := by
  obtain ⟨V,_,_,π,D,hD⟩ := G.lineOrbit_exists
  obtain ⟨x,hx,hn⟩ := hD.cone.nonempty
  exact ⟨_,hD.borel hx hn⟩

theorem Borel.conjugate (h : G.Borel B) (k : G.Borel C) :
    ∃ g : G.Point K, ∀ b, b ∈ B ↔ g⁻¹*b*g ∈ C := by
  obtain ⟨V,_,_,π,D,hD⟩ := G.lineOrbit_exists
  exact hD.conjugacy h k

end
end CharTwo.AffineGroup
