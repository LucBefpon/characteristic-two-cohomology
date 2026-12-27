import RealizationRank
import CharTwo.VertexSymmetricCotangent
import CharTwo.SymbolTorusProjection
import CharTwo.SymbolBorelTransport

/-! # First-order weights on the specified positive Borel

A function in its augmentation ideal with a nonzero linear class
defines a genuine tangent root of the opposite weight. This argument
uses no structure theorem about the Borel.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {r : ℕ} {T : H.Torus r} {x y : B}

theorem relativeSquare [Algebra.FiniteType L B] (C : Subgroup (H.Point L))
    (hx : x ∈ H.m) (hv : ∀ v ∈ subgroupLie C, H.jetCovector x v = 0) :
    x ∈ H.m ^ 2 ⊔ vanishIdeal (C : Set (H.Point L)) := by
  let := finiteLie H
  let I := vanishIdeal (C : Set (H.Point L))
  let S := (Submodule.restrictScalars L I).map H.jetCovector
  have hm : H.jetCovector x ∈ S := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv'
    apply hv
    intro a ha
    exact (Submodule.mem_dualCoannihilator v).mp hv' (H.jetCovector a)
      (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hm
  have hxz : x-z ∈ H.m ^ 2 := by
    apply (H.jetCovector_ker (a := x-z) (by
      rw [pow_one];exact H.m.sub_mem hx (vanishIdeal_le C hz))).mp
    rw [map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hxz,_,hz,sub_add_cancel _ _⟩

variable [Infinite L]
theorem diagonalMul {a b : Lattice r} (hx : x ∈ T.testWeights.eig H.diagonal a)
    (hy : y ∈ T.testWeights.eig H.diagonal b) : x*y ∈ T.testWeights.eig H.diagonal (a+b) := by
  apply T.test_eig_iff.mpr
  intro t
  have he : H.diagonal (T.τ t) (x*y) = H.diagonal (T.τ t) x * H.diagonal (T.τ t) y :=
    map_mul (conjugate _).pull _ _
  rw [he,T.test_eig_iff.mp hx t,T.test_eig_iff.mp hy t,character_add,Units.val_mul,
    smul_mul_assoc,mul_smul_comm,mul_smul]

theorem diagonalAug {a : Lattice r} (ha : a ≠ 0)
    (hx : x ∈ T.testWeights.eig H.diagonal a) : x ∈ H.m := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := L) ha
  rw [character_zero] at ht
  have he := congrArg H.ε (T.test_eig_iff.mp hx t)
  rw [H.diagonal_apply,Hom.counit,map_smul,smul_eq_mul] at he
  exact (H.mem_m _).mpr (by
    by_contra hn
    exact ht (Units.ext (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))))

theorem diagonalAugProj (T : H.Torus r) (hx : x ∈ H.m) (i : Lattice r) :
    T.diagonal_split.proj i x ∈ H.m := by
  apply T.diagonal_split.proj_mem (S := Submodule.restrictScalars L H.m) _ hx
  intro t _ y hy
  change H.ε (H.diagonal t y) = 0
  rw [H.diagonal_apply,Hom.counit]
  exact hy

theorem diagonalIdealProj {C : Subgroup (H.Point L)} (hc : T.τ.range ≤ C)
    (hx : x ∈ vanishIdeal (C : Set (H.Point L))) (i : Lattice r) :
    T.diagonal_split.proj i x ∈ vanishIdeal (C : Set (H.Point L)) := by
  apply T.diagonal_split.proj_mem (S := Submodule.restrictScalars L (vanishIdeal (C : Set (H.Point L)))) _ hx
  intro t ht y hy g hg
  rw [H.diagonal_apply,← Hom.point_eval,conjugate_at]
  exact hy _ (C.mul_mem (C.mul_mem (C.inv_mem (hc ht)) hg) (hc ht))

variable [Algebra.FiniteType L B] (E)

theorem borelCotangent {a : D.P} (ha : a ≠ 0) (hn : -a ∉ E.roots)
    (hx : x ∈ D.T.testWeights.eig H.diagonal a) :
    x ∈ H.m ^ 2 ⊔ vanishIdeal (D.plus : Set (H.Point L)) := by
  apply relativeSquare D.plus (diagonalAug ha hx)
  intro v hv
  let s : D.T.testWeights.Split H.localAction := adjointSplit E
  have hm : s.proj (-a) v ∈ subgroupLie D.plus := s.proj_mem
    (fun _ ht _ hy => subgroupLie_ad hy (D.torus_plus ht)) hv _
  have he (t) : H.jetCovector x (H.localAction (D.T.τ t) v) =
      (character (-a) t : L) * H.jetCovector x v := by
    change v.val.lin (H.diagonal (D.T.τ t)⁻¹ x) = _
    rw [← map_inv,D.T.test_eig_iff.mp hx,map_smul,character_inv,character_neg]
    rfl
  have h : H.jetCovector x (s.proj (-a) v) = H.jetCovector x v := by
    rw [← D.T.extract_value s]
    simp only [he,extract_self]
  by_contra hz
  have hn' : s.proj (-a) v ≠ 0 := fun h0 => hz (by rw [← h,h0,map_zero])
  exact hn ((E.positive _).mpr ⟨neg_ne_zero.mpr ha,_,hm,hn',D.T.test_eig_iff.mp
    (s.weight_proj (-a) v)⟩)

#print axioms relativeSquare
#print axioms borelCotangent
end PhaseTwo.Manuscript.Forms.Realization
