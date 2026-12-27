import PhaseTwo.ManuscriptOrbitJetSpan

/-!
# Counting the obstructed root directions

In the fixed tangent space quotient out the reduced centralizer and the
moving Levi directions. The exchanged pairs indexed by Ω give an actual
basis of this quotient. Independence follows by projecting the quadratic
errors to the individual fixed roots.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {p : d.RootGroups} {β : ↥(Omega d w) → (diffOp n).ker}

def rootQuotient (F : G.Flag) (n : G.Point K) :=
  (movingSum F n).mkQ.comp (diffOp n).ker.subtype

theorem independent_pairs (red : G.Reductive) (hs : p.RootSpaces)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hβ : ∀ i, ∃ c : K, c ≠ 0 ∧ obsMap red.smooth hi (β i) =
      c • Submodule.Quotient.mk (p := (diffOp n).range) (rootVec p i.val)) :
    LinearIndependent K (fun i => rootQuotient F n (β i)) := by
  choose c hc he using hβ
  rw [Fintype.linearIndependent_iff]
  intro l h ξ
  let v := ∑ i, l i • β i
  have hv : v.val ∈ movingSum F n := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change rootQuotient F n v = 0
    rw [show v = _ from rfl,map_sum]
    exact (Finset.sum_congr rfl (fun i _ => map_smul _ _ _)).trans h
  obtain ⟨b,hb,hb'⟩ := sum_obs red d hn hi v hv
  let t := ∑ i : ↥(Omega d w), (l i ^ 2 * c i) • rootVec p i.val
  have ht : obsMap red.smooth hi v = (diffOp n).range.mkQ t := by
    let q := AddMonoidHom.mk' (obsMap red.smooth hi) (obsMap_add red.smooth hi)
    change q v = _
    rw [show v = _ from rfl,show t = _ from rfl,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change obsMap red.smooth hi (l i • β i) = _
    rw [obsMap_smul,he,smul_smul,map_smul]
    rfl
  have hm : t - b ∈ (diffOp n).range := by
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_sub,sub_eq_zero]
    exact ht.symm.trans hb'
  obtain ⟨u,hu⟩ := hm
  have hf := ((mem_Omega d).mp ξ.property).1
  have hr := (Finset.mem_filter.mp hf).1
  have hproj := congrArg (d.weightProj ξ.val) hu
  rw [weightProj_diffOp_fixed_zero hs hn hi hf,map_sub,moving_projection red hn hi hf hb,
    sub_zero,show t = _ from rfl,map_sum,Finset.sum_eq_single ξ] at hproj
  · rw [map_smul,d.weightProj_same (rootVec_weight hs.support.signed p hr)] at hproj
    have hz := (smul_eq_zero.mp hproj.symm).resolve_right (rootVec_ne hs hr)
    have hsq := (mul_eq_zero.mp hz).resolve_right (hc ξ)
    rw [sq] at hsq
    exact mul_self_eq_zero.mp hsq
  · intro i _ hi'
    rw [map_smul,d.weightProj_other (Subtype.val_injective.ne hi'.symm)
      (rootVec_weight hs.support.signed p ((Finset.mem_filter.mp
        ((mem_Omega d).mp i.property).1).1)),smul_zero]
  exact fun h => (h (Finset.mem_univ ξ)).elim

theorem pair_count (red : G.Reductive) (d : F.Data)
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    finrank K (diffOp n).ker = finrank K (movingSum F n) + (Omega d w).card := by
  let := red.domain
  let := G.finite_lie
  obtain ⟨r,hd⟩ := root_structure K G red F d
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  choose u c hc he using (obsMap_Omega_linearIndependent red.smooth hs hd hw hn hi).2
  let β : ↥(Omega d w) → (diffOp n).ker := fun i => ⟨diffOp n (u i),diffOp_sq_zero hi _⟩
  have hβ (i) : ∃ a : K, a ≠ 0 ∧ obsMap red.smooth hi (β i) =
      a • Submodule.Quotient.mk (p := (diffOp n).range) (rootVec p i.val) := ⟨_,hc i,he i⟩
  let q := rootQuotient F n
  let V := Submodule.span K (Set.range fun i => q (β i))
  have hV : q.range = V := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v,rfl⟩
      change v.val ∈ V.comap (movingSum F n).mkQ
      refine kernel_span red r hd hw hn hi hβ ?_ ?_ v.property
      · intro x hx
        change Submodule.Quotient.mk (p := movingSum F n) x ∈ V
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hx]
        exact V.zero_mem
      exact fun i => Submodule.subset_span (Set.mem_range_self i)
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  have hk : q.ker = (movingSum F n).comap (diffOp n).ker.subtype := by
    ext v
    exact Submodule.Quotient.mk_eq_zero (movingSum F n)
  have h := q.finrank_range_add_finrank_ker
  rw [hV,hk,(Submodule.comapSubtypeEquivOfLe (movingSum_le F n)).finrank_eq,
    show V = _ from rfl,finrank_span_eq_card (independent_pairs red hs hn hi hβ),
    Fintype.card_coe,add_comm] at h
  exact h.symm

end PhaseTwo.ManuscriptOrbit
