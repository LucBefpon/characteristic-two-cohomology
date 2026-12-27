import EveSpinSigned

/-! A Borel choice is essential in partial rank. The same listed witnesses,
with every signed-axis test unchanged, can also give a non-open label. -/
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

theorem Axes.reverse_line (h : Axes u) :
    ∃ θ, (∀ i, pair (u i) θ = 2 * (i.val + 1 : ℤ)) ∧
      ∀ a, Pos alt u a → pair a θ ≠ 0 := by
  obtain ⟨θ,hθ⟩ := h.line (fun i => i.val + 1)
  refine ⟨θ,hθ,fun a ha => ?_⟩
  rcases ha with ⟨-,i,rfl⟩|⟨i,j,hij,b,rfl⟩
  · rw [hθ]
    omega
  rw [add_pair,pm_pair,hθ,hθ]
  split <;> omega

theorem Prefix.full {v : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice m}
    (h : Prefix u n v) {a : CharTwo.Lattice m} (ha : Pos alt u a ∨ Pos alt u (-a)) :
    v a = -a := by
  have neg (b) (hb : Pos alt u b) : v b = -b := by
    rcases hb with ⟨-,i,rfl⟩|⟨i,j,_,c,rfl⟩
    · rw [h i,ite_eq_left i.isLt]
    rw [map_add,map_pm,h i,h j,ite_eq_left i.isLt,ite_eq_left j.isLt,pm_neg]
    abel
  rcases ha with hp|hn
  · exact neg _ hp
  have q := neg _ hn
  rwa [map_neg,neg_inj] at q

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem Slots.bad_chamber (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r < n) (he : alt = true → Even r) (h₂ : Axes u)
    (hs : Prefix u r w) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∀ d' : D.Data, ∃ a ∈ d'.roots, w a ≠ a ∧ w a ∈ d'.roots := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr.le he
  obtain ⟨θ,hθ,hreg⟩ := h₂.reverse_line (alt := alt)
  have reg : J.T.RegularLine θ := by
    intro a ha x hx hw
    rcases h.shape red hπ ha hx hw with hp|hm
    · exact hreg _ hp
    have q := hreg _ hm
    rwa [neg_pair,neg_ne_zero] at q
  obtain ⟨B,C,hB,hC,hBC,hpos⟩ := inherited_chamber red J.T J.maximal reg
  let D := onTorus J.T J.maximal hB hC hBC
  refine ⟨B,C,hB,hC,hBC,fun d' => ?_⟩
  have pos (a) (ha : Pos alt u a ∨ Pos alt u (-a)) (hp : 0 < pair a θ) : a ∈ d'.roots := by
    have hs' := (Slots.signed (J := D) red hπ hn hd h h₂ d' a).mpr ha
    refine ((d'.mem_signedRoots _).mp hs').resolve_right (fun hneg => ?_)
    obtain ⟨hne,x,hx,hx',hw⟩ := (d'.positive _).mp hneg
    have q : 0 < pair (-a) θ := hpos (-a) hne x hx hx' hw
    rw [neg_pair] at q
    omega
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨r,hr⟩
  have ij : i < j := hl
  have e : w (u j - u i) = u i + u j := by
    rw [map_sub,hs i,hs j,ite_eq_left (show i.val < r from hl),
      ite_eq_right (show ¬j.val < r from lt_irrefl _)]
    abel
  refine ⟨u j - u i,pos _ (.inr (.inr ⟨i,j,ij,true,?_⟩)) ?_,?_,?_⟩
  · exact (neg_sub _ _).trans (sub_eq_add_neg _ _)
  · rw [sub_pair,hθ,hθ]
    omega
  · rw [e]
    intro eq
    have h' : u i + u j = -u i + u j := eq.trans (by abel)
    exact h₂.no_neg i (add_right_cancel h')
  rw [e]
  apply pos (u i + u j) (.inl (.inr ⟨i,j,ij,false,rfl⟩))
  rw [add_pair,hθ,hθ]
  omega

variable {a : Axis π} {E : Identification a}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

theorem SignedAt.bad_flag (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r < n)
    (he : alt = true → Even r) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∃ d' : D.Data, SignedAt E r D d' g w c k y ∧ ¬ OpenAt D g ∧
        ∀ z : G.Point K, z^2 = 1 → ¬ OpenCell D z g := by
  obtain ⟨h,h₂,hs⟩ := q.coordinates
  obtain ⟨hR,hk,hy,hg,hi,hw,_,_,ht⟩ := q
  obtain ⟨B,C,hB,hC,hBC,hbad⟩ := h.bad_chamber red hπ hl hr he h₂ hs
  let D := onTorus J.T J.maximal hB hC hBC
  obtain ⟨d'⟩ := D.data_exists red
  obtain ⟨b,hb,hne,hpos⟩ := hbad d'
  have no (z : G.Point K) (hz : z ^ 2 = 1) (hc : OpenCell D z g) : False := by
    have hneg := ((open_label red d' hz hw hc).2.2 b hb).resolve_left hne
    exact (d'.index_geometry red).1.signed.asymmetric hpos hneg
  exact ⟨B,C,hB,hC,hBC,d',⟨hR,hk,hy,hg,hi,hw,weyl_of_normalizer red d' hw hi,
    normalizer_reflections red d' hw,ht⟩,
    fun ho => no _ ((invol_iff g).mpr hi) (open_cell_self ho),no⟩

theorem SignedAt.full (q : SignedAt E n J d g w c k y) (red : G.Reductive)
    (hπ : CentralIsogeny π) (hl : 1 ≤ n) (he : alt = true → Even n) (x : Null G)
    (hx : project π x.val = printed K n n alt) :
    OpenAt J g ∧ OpenCell J (expPoint red x).val g := by
  obtain ⟨h,h₂,hs⟩ := q.coordinates
  have signs (b) (hb : b ∈ d.roots) : w b = b ∨ -w b ∈ d.roots := by
    obtain ⟨hb',v,hv,hw⟩ := (d.signed_roots red _).mp ((d.mem_signedRoots _).mpr (.inl hb))
    right
    rw [hs.full (h.shape red hπ hb' hv hw),neg_neg]
    exact hb
  obtain ⟨ha,hc,_⟩ := q.original red hπ hl le_rfl he x hx
  exact ⟨ha.mpr signs,hc.mpr signs⟩

#print axioms Slots.bad_chamber
#print axioms SignedAt.bad_flag
#print axioms SignedAt.full
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
