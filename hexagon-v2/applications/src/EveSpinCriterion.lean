import EveSpinFixed

/-! Simultaneous test at a fixed signed witness. The equality of the
two choices of X and openness of the signed label are separate tests. -/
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
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B₀]

theorem Slots.simultaneous (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (a : Axis π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w)
    (x : Null G) (hx : project π x.val = blocks K alt o (indices n r)) :
    (∃! p : dL.CascadeParameters, ι.point p.n = g ∧ ι.tangent p.X = x.val ∧
      OpenAt J g ∧ OpenAt J (expPoint red x).val ∧ OpenCell J (expPoint red x).val g ∧
      ∃ b ∈ JL.plus,
        tr x (ι.point b) = psiPoint red ⟨g,(invol_iff _).mpr hi⟩ ∧
        ι.point b * (expPoint red x).val * (ι.point b)⁻¹ = g) ↔
      _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r) ∧
        ∀ b ∈ d.roots, w b = b ∨ -w b ∈ d.roots := by
  have test := h.fixed_iff red hπ a hl hr he h₂ hg hw hi redL hι hp
  have cell := h.cell_iff red hπ hl hr he h₂ hg hw hi d x o hx
  constructor
  · rintro ⟨p,⟨_,hX,_,_,hc,_⟩,_⟩
    exact ⟨((test p).mp (by rw [hX,hx])).2,cell.mp hc⟩
  rintro ⟨hc,hs⟩
  obtain ⟨p,hn,hu⟩ := prescribed_product red hw hi redL hι hp
  have hm := (test p).mpr ⟨hn,hc⟩
  let y := lieImage ι ⟨p.X,(p.manuscript redL).2.1⟩
  have hX : ι.tangent p.X = x.val := null_ext red hπ y.property x.property (hm.trans hx.symm)
  have hgo := (h.open_iff red hπ h₂ (h.signs hg hw) hw hi d).mpr hs
  obtain ⟨b,hb,hb'⟩ := match_levi red redL hι hp hw ((invol_iff _).mpr hi) p
  have ht : tr x b = psiPoint red ⟨g,(invol_iff _).mpr hi⟩ := by
    rw [hX] at hb'
    exact Subtype.ext hb'
  have hz : b * (expPoint red x).val * b⁻¹ = g := by
    rw [← expPoint_equivariant]
    change (expPoint red (tr x b)).val = g
    rw [ht,expPoint_psiPoint]
  refine ⟨p,⟨hn,hX,hgo,open_translate hb.1 hz hgo,cell.mpr hs,?_⟩,fun q hq => hu q hq.1⟩
  rw [← levi_borel red redL hp] at hb
  obtain ⟨c,hc',rfl⟩ := hb
  exact ⟨c,hc',ht,hz⟩

variable {a : Axis π} {E : Identification a}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

/-- No change of any SignedImage witness. The supplied flag determines
whether both the matrix and open label can be retained. -/
theorem SignedAt.same_flag (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (redL : L.Reductive) (hι : IsLevi ι)
    (hp : RootPosition d ι dL e w) (x : Null G) (hx : project π x.val = printed K n r alt) :
    JL.plus.map (ι.point (R := K)) = J.plus ⊓ (ι.point (R := K)).range ∧
    (∃! p : dL.CascadeParameters, ι.point p.n = g) ∧
    (∀ p : dL.CascadeParameters, project π (ι.tangent p.X) = printed K n r alt ↔
      ι.point p.n = g ∧ levi_cascade dL e = rootsOfBlocks (weights c k) (indices n r)) ∧
    (OpenCell J (expPoint red x).val g ↔ ∀ b ∈ d.roots, w b = b ∨ -w b ∈ d.roots) ∧
    ((∃! p : dL.CascadeParameters, ι.point p.n = g ∧ ι.tangent p.X = x.val ∧
      OpenAt J g ∧ OpenAt J (expPoint red x).val ∧ OpenCell J (expPoint red x).val g ∧
      ∃ b ∈ JL.plus, ∃ hsq : g^2 = 1, tr x (ι.point b) = psiPoint red ⟨g,hsq⟩ ∧
        ι.point b * (expPoint red x).val * (ι.point b)⁻¹ = g) ↔
      levi_cascade dL e = rootsOfBlocks (weights c k) (indices n r) ∧
        ∀ b ∈ d.roots, w b = b ∨ -w b ∈ d.roots) := by
  obtain ⟨h,h₂,_⟩ := q.coordinates
  obtain ⟨_,_,_,hg,hi,hw,_⟩ := q
  refine ⟨levi_borel red redL hp,prescribed_product red hw hi redL hι hp,
    h.fixed_iff red hπ a hl hr he h₂ hg hw hi redL hι hp,
    h.cell_iff red hπ hl hr he h₂ hg hw hi d x false hx,?_⟩
  have hsq : g^2 = 1 := (invol_iff _).mpr hi
  simpa only [exists_prop_of_true hsq] using
    h.simultaneous red hπ a hl hr he h₂ hg hw hi redL hι hp x hx

#print axioms Slots.simultaneous
#print axioms SignedAt.same_flag
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
