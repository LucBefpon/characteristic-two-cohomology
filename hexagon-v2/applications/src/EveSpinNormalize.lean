import EveSpinBlades

/-! Normalize the two-sided Gauss parameters themselves, so the displayed
matrix is the exact image of CascadeParameters.X for a verified choice. -/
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
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity Polynomial
variable [IsAlgClosed K]

theorem rescale_minus {a : J.P} (p : d.Root a) (c : Kˣ) :
    (Root.rescale p c).minus.vector = (c : K) • p.minus.vector := by
  let q := (Root.rescale p c).minus
  apply Subtype.ext
  apply Dual.ext
  intro f
  have h : q.path.eval f = (p.minus.path.eval f).comp (C (c : K) * X) := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,q.path_at,eval_comp,eval_mul,eval_C,eval_X,
      ← Point.specializeAt_eval,p.minus.path_at]
    rfl
  change q.vector.val.lin f = (c : K) * p.minus.vector.val.lin f
  rw [Parameter.vector_apply,h,Parameter.vector_apply,Arc.coeff_one_comp_mul]

def Normalized (π : G.Hom (special K n alt)) (ι : L.Hom G) (o : Bool)
    (v : Fin n → JL.P) (p : dL.CascadeParameters) : Prop :=
  ∀ i : dL.cascade, Blade v o i.val (project π (ι.tangent (p.E i)))

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B₀] {u : Fin n → J.P}

theorem Slots.normalize (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hn : 0 < n) (hd : alt = true → 2 ≤ n) (hb : Based alt d u)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w)
    (p : dL.CascadeParameters) :
    ∃ c : dL.cascade → Kˣ, Normalized π ι o (alongLevi e u)
      (show dL.CascadeParameters from ⟨fun i => Root.rescale (p.root i) (c i)⟩) := by
  have hv := p.negative redL
  have hh (i : dL.cascade) : ∃ c : Kˣ,
      Blade (alongLevi e u) o i.val (project π (ι.tangent ((c : K) • p.E i))) := by
    have ha := ((hp.positive i.val).mp (dL.recursion.subset i.property)).1
    obtain ⟨x,hx,hw,he⟩ := h.blade red hπ hn hd ((hb _).mp ha)
    have hwp := embedded_weight hp.matches (hv i).2
    rw [map_neg] at hwp
    have hne : ι.tangent (p.E i) ≠ 0 := fun he =>
      (hv i).1 (ι.inj_tangent hι.1 (he.trans (map_zero _).symm))
    obtain ⟨rank,_⟩ := root_structure K G red J d
    obtain ⟨c,hc⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp ha).1) hwp hne hw
    have hc' : c ≠ 0 := fun hz => hx (by rw [hc,hz,zero_smul])
    refine ⟨Units.mk0 c hc',?_⟩
    rw [map_smul,Units.val_mk0,← hc]
    exact he.pull e
  choose c hc using hh
  refine ⟨c,fun i => ?_⟩
  change Blade _ _ _ (project π (ι.tangent (Root.rescale (p.root i) (c i)).minus.vector))
  rw [rescale_minus]
  exact hc i

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B₀] in
theorem Normalized.matrix {v : Fin n → JL.P} {p : dL.CascadeParameters}
    (hv : Normalized π ι o v p) (h₂ : Axes v)
    (hc : dL.cascade = rootsOfBlocks v (indices n r)) (hr : r ≤ n)
    (he : alt = true → Even r) :
    project π (ι.tangent p.X) = blocks K alt o (indices n r) := by
  let f (a : JL.P) := if ha : a ∈ dL.cascade then
    project π (ι.tangent (p.E ⟨a,ha⟩)) else 0
  have eq : project π (ι.tangent p.X) = ∑ a ∈ dL.cascade, f a := by
    rw [CascadeParameters.X,map_sum,map_sum,← Finset.sum_attach dL.cascade f,
      Finset.attach_eq_univ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [f,dite_eq_left i.property]
  rw [eq,hc]
  apply blade_sum h₂ (indices_lt _ _) (by rw [indices_length hr]; exact he)
  intro a ha
  rw [← hc] at ha
  simp only [f,dite_eq_left ha]
  exact hv ⟨a,ha⟩

theorem Slots.cascade_matrix (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hs : Prefix u r w)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w) :
    ∃ p : dL.CascadeParameters, Normalized π ι o (alongLevi e u) p ∧
      project π (ι.tangent p.X) = blocks K alt o (indices n r) := by
  obtain ⟨p⟩ := dL.cascadeParameters_exist redL
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  obtain ⟨_,hv⟩ := h.normalize red hπ hn hd hb redL hι hp p
  exact ⟨_,hv,hv.matrix (h₂.pull e) (h.cascade h₂ hb hs hr he redL hp) hr he⟩

#print axioms rescale_minus
#print axioms Slots.normalize
#print axioms Normalized.matrix
#print axioms Slots.cascade_matrix
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
