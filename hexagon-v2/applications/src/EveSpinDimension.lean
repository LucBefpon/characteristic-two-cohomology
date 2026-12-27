import EveSpinCount
import PhaseTwo.ManuscriptOrbitPairs
import ExtensionA204.OrbitAndOrdinary

/-! The dimension claimed beside the printed formula, using the actual
rank, pair count and obstruction set in the released dimension theorem. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable {u : Fin n → J.P} {g : G.Point K}
open CharTwo.ExtensionA204.OrbitAndOrdinary
open _root_.PhaseTwo.Orbit

theorem card_index (n : ℕ) (alt : Bool) :
    Fintype.card (Index n alt) = 2*n + if alt then 0 else 1 := by
  change Fintype.card (Fin (2*n) ⊕ Fin (if alt then 0 else 1)) = _
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

private theorem count_sub (hl : 1 ≤ r) (hr : r ≤ n) (alt : Bool) :
    (n*n - (if alt then n else 0)) -
      ((n-r)*(n-r) - (if alt then n-r else 0)) + r =
      r * (Fintype.card (Index n alt) - r) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [card_index,Nat.add_sub_cancel_left]
  have h₁ : s ≤ s*s := by nlinarith
  have h₂ : r ≤ r*(r+2*s) := by nlinarith
  have h₃ : (r+s)*(r+s) = s*s + r*(r+2*s) := by ring
  cases alt
  · simp only [Bool.false_eq_true,ite_false,Nat.sub_zero]
    rw [show 2*(r+s)+1-r = (r+2*s)+1 by omega,Nat.mul_add r (r+2*s),mul_one]
    omega
  simp only [ite_true,add_zero]
  rw [show 2*(r+s)-r = r+2*s by omega]
  omega

omit [CharP K 2] in
theorem Based.pairs (hb : Based alt d u) (hd : d.Signed) (h₂ : Axes u)
    (hs : Prefix u r w) (hl : 1 ≤ r) (hr : r ≤ n) :
    p_w d w + r = r * (Fintype.card (Index n alt) - r) := by
  have hR : d.roots = (grid alt Finset.univ).image (gridRoot u) := by
    ext a
    rw [hb,grid_iff]
    simp only [OnList,Finset.mem_toList,Finset.mem_univ,true_and,Pos]
  have hF : d.roots.filter (fun a => w a = a) =
      (grid alt (Finset.univ \ initial n r)).image (gridRoot u) := by
    ext a
    rw [Finset.mem_filter,hb,hs.fixed_iff h₂,grid_iff]
  rw [p_w_eq_N_sub_fixed_pos hd]
  change d.roots.card - _ + r = _
  rw [hF,hR,Finset.card_image_of_injective _ h₂.grid_inj,
    Finset.card_image_of_injective _ h₂.grid_inj,grid_card,grid_card,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),initial_card hr,
    Finset.card_univ,Fintype.card_fin]
  exact count_sub hl hr alt

variable [IsAlgClosed K] [Algebra.FiniteType K A]

omit [Algebra.FiniteType K A] in
theorem Slots.anti_rank [Algebra.FiniteType K B₀] (h : Slots π J.T o u)
    (h₂ : Axes u) (hb : Based alt d u) (hs : Prefix u r w)
    (hr : r ≤ n) (he : alt = true → Even r) (redL : L.Reductive)
    (hp : RootPosition d ι dL e w) : r_w w = r := by
  obtain ⟨rankL,_⟩ := root_structure K L redL JL dL
  have hc := cascade_push hp
    (InvolutionCascade.of_w₀ rankL.support.signed (dL.orbit_expansion redL).1)
  rw [← cascade_card_eq_r_w hc,(h.levi_cascade h₂ hb hs hr he redL hp).1,
    rootsOfBlocks_card h₂ (indices_lt _ _),indices_length hr]

def Dimensions (red : G.Reductive) (d : J.Data) (w : J.P ≃ₗ[ℤ] J.P) (g : G.Point K)
    (n r : ℕ) (alt : Bool) : Prop :=
  r_w w = r ∧ p_w d w + r_w w = r * (Fintype.card (Index n alt) - r) ∧ Omega d w = ∅ ∧
    ∀ x : Null G, IsConj (expPoint red x).val g →
      ringKrullDim (CharTwo.AstraSprint.Orbit.Coord x.property) =
        ↑(r * (Fintype.card (Index n alt) - r)) ∧
      ringKrullDim (GroupCoord red x) = ↑(r * (Fintype.card (Index n alt) - r))

theorem Slots.dimensions (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hs : Prefix u r w)
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) :
    Dimensions red d w g n r alt := by
  obtain ⟨redL,_,_,_,JL,dL,e,hp,_⟩ := moving_data red d hw hi
  obtain ⟨rank,_⟩ := root_structure K G red J d
  have ht := h.anti_rank h₂ hb hs hr he redL hp
  have hq : p_w d w + r_w w = r * (Fintype.card (Index n alt) - r) := by
    rw [ht,hb.pairs rank.support.signed h₂ hs hl hr]
  have ho := h.omega_empty red hπ h₂ hs d
  refine ⟨ht,hq,ho,fun x hx => ?_⟩
  have H := dimension_of_pair red d hw ((invol_iff _).mpr hi) x hx
  rw [hq,ho,Finset.card_empty,add_zero] at H
  exact ⟨H.1,H.2.1⟩

#print axioms card_index
#print axioms Based.pairs
#print axioms Slots.anti_rank
#print axioms Slots.dimensions
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
