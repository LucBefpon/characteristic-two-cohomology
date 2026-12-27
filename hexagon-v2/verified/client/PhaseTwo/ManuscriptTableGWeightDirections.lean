import PhaseTwo.ManuscriptTableGDirections

/-!
# Weights reached from the long root subgroups

The positive root spaces are Borel directions. The negative long root
spaces centralize the toral element, and translating by the negative
highest short root fixes them. We also isolate the linear term of an
adjoint polynomial when all other terms are known to lie in a subspace.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

variable {t : TorusPoints K F.rank}

omit [Algebra.FiniteType K A] in
theorem upper (h : p.RootSpaces) (ha : a ∈ d.roots) (hx : F.T.Weight a x) :
    x ∈ directions F.plus := by
  obtain ⟨c,rfl⟩ := h.plus _ ha _ hx
  exact (directions F.plus).smul_mem c (parameter (p.root _ ha).plus
    (fun y => ((p.root _ ha).positive y).1))

omit [Algebra.FiniteType K A] in
theorem fixed_direction (h : p.RootSpaces) (ha : a ∈ d.signedRoots)
    (hc : character a t = 1) (hx : F.T.Weight a x) :
    x ∈ directions (central (F.T.τ t)) := by
  rcases (d.mem_signedRoots _).mp ha with ha|ha
  · obtain ⟨c,rfl⟩ := h.plus _ ha _ hx
    exact (directions _).smul_mem c
      (parameter (p.root _ ha).plus (centralizes _ hc))
  obtain ⟨c,rfl⟩ := h.minus _ ha _ (by rw [neg_neg]; exact hx)
  exact (directions _).smul_mem c
    (parameter (p.root _ ha).minus (centralizes _ (by rw [neg_neg]; exact hc)))

theorem support (red : G.Reductive) {i j : ℤ} (hi : i ≠ 0)
    (hx : F.T.Weight (rt ht i j) x) (hn : x ≠ 0) :
    Positive i j ∨ Positive (-i) (-j) := by
  have h : rt ht i j ≠ 0 := by
    intro he
    have e : rt ht i j = rt ht 0 0 := by rw [he,rt,zero_smul,zero_smul,add_zero]
    exact hi ((rt_eq ht).mp e).1
  exact (signed ht red _ _).mp ((d.mem_signedRoots _).mpr
    ((reductive_root_hypotheses d red).1 _ h _ hn hx))

theorem bottom_fixed (red : G.Reductive) (q : F.Parameter (-rt ht 2 1))
    {i j : ℤ} (ha : i = -3 ∨ (i = 0 ∧ j = -1))
    (hx : F.T.Weight (rt ht i j) x) : localAd (q.u 1) x = x := by
  apply q.fixed_of_terms
  intro n hn
  have h := q.term_weight hx n
  rw [smul_neg,times,neg,plus] at h
  by_contra he
  have hu := support ht red (by omega) h he
  unfold Positive at hu
  omega

theorem top_fixed (red : G.Reductive) (q : F.Parameter (rt ht 2 1))
    {j : ℤ} (hx : F.T.Weight (rt ht 3 j) x) : localAd (q.u 1) x = x := by
  apply q.fixed_of_terms
  intro n hn
  have h := q.term_weight hx n
  rw [times,plus] at h
  by_contra he
  have hu := support ht red (by omega) h he
  unfold Positive at hu
  omega

theorem bottom (red : G.Reductive) (h : p.RootSpaces) (h₃ : z^3 = 1)
    (q : F.Parameter (-rt ht 2 1)) {i j : ℤ} (ha : i = -3 ∨ (i = 0 ∧ j = -1))
    (hb : rt ht i j ∈ d.signedRoots) (hx : F.T.Weight (rt ht i j) x) :
    x ∈ space F (q.u 1) (toral ht z) := by
  have hc := fixed_long ht red h₃ (i := i) (j := j) (by omega)
  have hv := fixed_direction h hb hc hx
  exact (bottom_fixed ht red q ha hx) ▸ (shifted (u := q.u 1) hv)

theorem first_term (q : F.Parameter a) {D : Submodule K G.lie}
    (hx : x ∈ D) (hy : localAd (q.u 1) x ∈ D)
    (hk : ∀ n : ℕ, 2 ≤ n → q.term x n ∈ D) : G.model.ad x q.vector ∈ D := by
  obtain ⟨N,hN,he⟩ := q.expansion x
  rw [he,← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (show 1 < N by omega))] at hy
  have h : (∑ i ∈ (Finset.range N).erase 1, (1 : K)^i • q.term x i) ∈ D := by
    refine D.sum_mem fun i hi => D.smul_mem _ ?_
    have hh := (Finset.mem_erase.mp hi).1
    rcases (show i = 0 ∨ 2 ≤ i by omega) with rfl | hh
    · rwa [q.term_zero]
    exact hk _ hh
  simpa only [add_sub_cancel_left,one_pow,one_smul,q.term_one] using D.sub_mem hy h

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
