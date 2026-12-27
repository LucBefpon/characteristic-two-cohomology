import PhaseTwo.ManuscriptSteinbergDensity
import PhaseTwo.ACQuotient
import PhaseTwo.ManuscriptEarlyFormsRootPin

/-! # A simple system and its fundamental weights from the simple coroot coordinates -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem fundamental_coordinates (hc : Function.Bijective (restriction d)) :
    ∃ (e : Fin F.rank ≃ Node d) (ω : Fin F.rank → F.P),
      (∀ i j, Lattice.pair (ω i) (d.coroot (e j).val) = if j = i then 1 else 0) ∧
      ∀ a : F.P, (∑ i, Lattice.pair a (d.coroot (e i).val) • ω i) = a := by
  let h := LinearEquiv.ofBijective (restriction d) hc
  have hcard : Fintype.card (Fin F.rank) = Fintype.card (Node d) := by
    simpa only [Flag.P,CharTwo.Lattice,Module.finrank_pi] using h.finrank_eq
  let e := Fintype.equivOfCardEq hcard
  let ω := fun i => h.symm (Pi.single (e i) 1)
  have hw (i j : Fin F.rank) : Lattice.pair (ω i) (d.coroot (e j).val) =
      if j = i then 1 else 0 := by
    change h (h.symm _) (e j) = _
    simp only [h.apply_symm_apply,Pi.single_apply,e.injective.eq_iff]
  refine ⟨e,ω,hw,fun a => hc.1 ?_⟩
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  change Lattice.pair _ (d.coroot (e j).val) = Lattice.pair a _
  rw [Lattice.sum_pair,Finset.sum_eq_single j]
  · rw [Lattice.smul_pair,hw,ite_eq_left rfl,mul_one]
  · intro i _ hi
    rw [Lattice.smul_pair,hw,ite_eq_right (Ne.symm hi),mul_zero]
  · exact fun hx => (hx (Finset.mem_univ _)).elim

theorem based [Algebra.FiniteType K A] [IsDomain A] (g : Geometry d)
    (hc : Function.Bijective (restriction d)) :
    ∃ D : System d, ∀ i, d.Dominant (D.ω i) := by
  obtain ⟨e,ω,hw,hb⟩ := fundamental_coordinates hc
  obtain ⟨P⟩ := g.pins
  have hω (i) : d.Dominant (ω i) := by
    apply (g.support.positive.dominant_simple _).mpr
    intro a ha
    obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    have he := hw i j
    rw [hj] at he
    change Lattice.pair (ω i) (d.coroot a) = _ at he
    rw [he]
    split <;> decide
  have hr (i) : 0 < d.height (ω i) := by
    rw [d.height_sum]
    refine Finset.sum_pos' (hω i) ⟨(e i).val,node_root _,?_⟩
    rw [hw,ite_eq_left rfl]
    decide
  exact ⟨⟨fun i => (e i).val, fun i => (e i).property,
    (simpleRoots_linearIndependent g.support).comp e e.injective,
    fun i => g.support.positive _ (node_root _),ω,hw,hb,hr,fun i => P _ (node_root _)⟩,hω⟩

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
