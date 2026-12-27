import EveSpinNormalize

/-! The Borel match at the aligned representative, the open cell of the class,
and the action of the actual signed lift interchanging the two slot conventions. -/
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
open CharTwo.Extension CharTwo.AstraSprint.Levi
variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem Slots.matched (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hs : Prefix u r w) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (x : Null G)
    (hx : project π x.val = blocks K alt o (indices n r)) :
    ∃ b ∈ J.plus ⊓ moving_group J g,
      tr x b = psiPoint red ⟨g,(invol_iff _).mpr hi⟩ ∧
      b * (expPoint red x).val * b⁻¹ = g := by
  obtain ⟨redL,hι,_,_,JL,dL,e,hp,_⟩ := moving_data red d hw hi
  obtain ⟨p,_,hp'⟩ := h.cascade_matrix red hπ hl hr he h₂ hb hs redL hι hp
  let H := moving_group J g
  let z := lieImage (Hull.incl H) ⟨p.X,(p.manuscript redL).2.1⟩
  have hz : x = z := Subtype.ext (null_ext red hπ x.property z.property (hx.trans hp'.symm))
  obtain ⟨b,⟨hb₁,hb₂⟩,he'⟩ := match_levi red redL hι hp hw ((invol_iff _).mpr hi) p
  have hc : G.Closed (H : Set (G.Point K)) := neutral_closed (Hull.centralizer_closed _)
  have ht : tr x b = psiPoint red ⟨g,(invol_iff _).mpr hi⟩ := by
    rw [hz]
    exact Subtype.ext he'
  refine ⟨b,⟨hb₁,(Hull.rational H hc).le hb₂⟩,ht,?_⟩
  refine (expPoint_equivariant red b x).symm.trans ?_
  change (expPoint red (tr x b)).val = g
  rw [ht,expPoint_psiPoint]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem cell_of_conj {y : G.Point K} (hg : OpenAt J g) (hc : IsConj y g) : OpenCell J y g := by
  refine ⟨1,J.plus.one_mem,1,J.plus.one_mem,?_⟩
  rw [one_mul,mul_one]
  exact ⟨hc,hg⟩

theorem Slots.aligned (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hs : Prefix u r w) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (x : Null G)
    (hx : project π x.val = blocks K alt o (indices n r)) :
    OpenAt J g ∧ OpenAt J (expPoint red x).val ∧ OpenCell J (expPoint red x).val g ∧
      ∀ (z : G.Point K) (v : J.P ≃ₗ[ℤ] J.P), J.Implements z v.toLinearMap →
        OpenCell J (expPoint red x).val z → w = v := by
  have hg := h.open_at red hπ h₂ hb hs hw hi
  obtain ⟨b,hb',_,hb''⟩ := h.matched red hπ hl hr he h₂ hb hs hw hi x hx
  have hc := cell_of_conj hg (isConj_iff.mpr ⟨b,hb''⟩)
  exact ⟨hg,open_translate hb'.1 hb'' hg,hc,fun _ _ hv => open_cell_unique red d hw hv hc⟩

theorem swap_lift (red : G.Reductive) (hπ : CentralIsogeny π)
    (hs : Swaps r (toMatrix (π.point g))) {x z : Null G}
    (hx : project π x.val = blocks K alt o (indices n r))
    (hz : project π z.val = blocks K alt (!o) (indices n r)) :
    tr x g = z ∧ g * (expPoint red x).val * g⁻¹ = (expPoint red z).val := by
  have eq : tr x g = z := by
    apply Subtype.ext
    apply null_ext red hπ (tr x g).property z.property
    change project π (localAd g x.val) = _
    rw [project_ad red,hx,hz,swaps_blocks (spec _ π) hs o _
      (fun i hi => (indices_mem i).mp hi),mul_assoc,← map_mul,← map_mul,mul_inv_cancel,
      map_one,map_one,mul_one]
  exact ⟨eq,(expPoint_equivariant red g x).symm.trans (congrArg (fun y =>
    (expPoint red y).val) eq)⟩

theorem Slots.class_conjugate (h : Slots π J.T o u) (red : G.Reductive)
    (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (h₂ : Axes u) (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (x : Null G) (t : Bool)
    (hx : project π x.val = blocks K alt t (indices n r)) : IsConj (expPoint red x).val g := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  obtain ⟨B,C,hB,hC,hBC,hb⟩ := h.chamber red hπ hn hd J.maximal h₂
  let D := onTorus J.T J.maximal hB hC hBC
  obtain ⟨d⟩ := D.data_exists red
  have hz (z : Null G) (e : project π z.val = blocks K alt o (indices n r)) :
      IsConj (expPoint red z).val g := by
    obtain ⟨b,_,_,h'⟩ := Slots.matched (J := D) h red hπ hl hr he h₂ (hb d)
      (h.signs hg hw) hw hi z e
    exact isConj_iff.mpr ⟨b,h'⟩
  by_cases e : t = o
  · exact hz x (by rw [hx,e])
  have e' : (!t) = o := by cases o <;> cases t <;> first | rfl | exact (e rfl).elim
  apply IsConj.trans (isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩)
  apply hz (tr x g)
  change project π (localAd g x.val) = _
  rw [project_ad red,hx,swaps_blocks (spec _ π) hg t _
    (fun i hi => (indices_mem i).mp hi),e',mul_assoc,← map_mul,← map_mul,
    mul_inv_cancel,map_one,map_one,mul_one]

theorem Slots.cell_iff (h : Slots π J.T o u) (red : G.Reductive)
    (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (h₂ : Axes u) (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (d : J.Data) (x : Null G) (t : Bool)
    (hx : project π x.val = blocks K alt t (indices n r)) :
    OpenCell J (expPoint red x).val g ↔ ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots :=
  ⟨fun hc => (open_label red d (expPoint red x).property hw hc).2.2,
    fun hs => cell_of_conj ((h.open_iff red hπ h₂ (h.signs hg hw) hw hi d).mpr hs)
      (h.class_conjugate red hπ hl hr he h₂ hg hw hi x t hx)⟩

#print axioms Slots.matched
#print axioms Slots.aligned
#print axioms swap_lift
#print axioms Slots.class_conjugate
#print axioms Slots.cell_iff
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
