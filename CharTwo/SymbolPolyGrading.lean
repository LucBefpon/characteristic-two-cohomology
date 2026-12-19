import CharTwo.SymbolSections
import CharTwo.SymbolVertexSupport

/-!
# Polynomial cohomology grading and eventual detection

Projection to a homogeneous component acts on the quotient of cycles by
boundaries. The vertex kernel is finite-dimensional, so this projection
annihilates it uniformly in large degrees. On a reduced puncture this
detects every sufficiently high homogeneous class by evaluation.
-/

namespace CharTwo.Symbol
open Vertex MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K ι : Type} [Field K] {D : Differential K (Poly ι K)}
  (h : Quadratic D)

/-- Linear projection on polynomial cycles. -/
def polyCycleProj (h : Quadratic D) (n : ℕ) : D.cycles →ₗ[K] D.cycles where
  toFun z := ⟨component (n : ℤ) z.val, h.component_cycle _ z⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem polyCycleProj_kill (n : ℕ) (z : D.cycles) (hz : D.cls z = 0) :
    D.cls (polyCycleProj h n z) = 0 := by
  obtain ⟨y, hy⟩ := D.cls_eq_zero_iff.mp hz
  apply D.cls_eq_zero_iff.mpr
  refine ⟨component ((n : ℤ)-1) y, ?_⟩
  rw [h.d_component, sub_add_cancel, hy]
  rfl

def polyProjData (h : Quadratic D) (n : ℕ) :
    {g : D.cycles →ₗ[K] D.H // D.cls.toLinearMap.ker ≤ g.ker} :=
  ⟨D.cls.toLinearMap.comp (polyCycleProj h n), fun z hz => polyCycleProj_kill h n z hz⟩

/-- Projection on cohomology, independently of a presentation by generators. -/
def polyProj (h : Quadratic D) (n : ℕ) : D.H →ₗ[K] D.H :=
  LinearMap.liftOfSurjective (f := D.cls.toLinearMap) D.cls_surjective (polyProjData h n)

theorem polyProj_cls (n : ℕ) (z : D.cycles) :
    polyProj h n (D.cls z) = D.cls (polyCycleProj h n z) := by
  let e := LinearMap.liftOfSurjective (f := D.cls.toLinearMap) (M₃ := D.H) D.cls_surjective
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply (polyProjData h n))) z

abbrev polyPiece (D : Differential K (Poly ι K)) (n : ℕ) : Submodule K D.H :=
  D.piece (homogeneousSubmodule ι K n)

theorem polyProj_piece (q : ℕ) {n : ℕ} {x : D.H} (hx : x ∈ polyPiece D n) :
    polyProj h q x = if q = n then x else 0 := by
  obtain ⟨z, hz, rfl⟩ := D.mem_piece.mp hx
  rw [polyProj_cls]
  have he : (polyCycleProj h q z).val = if q = n then z.val else 0 := by
    change component (q : ℤ) z.val = _
    rw [(hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hz)).component_eq]
    simp only [Int.natCast_inj]
  by_cases hq : q = n
  · rw [ite_eq_left hq] at he ⊢
    rw [show polyCycleProj h q z = z from Subtype.ext he]
  · rw [ite_eq_right hq] at he ⊢
    rw [show polyCycleProj h q z = 0 from Subtype.ext he, map_zero]

theorem polyPiece_mul {n m : ℕ} {x y : D.H}
    (hx : x ∈ polyPiece D n) (hy : y ∈ polyPiece D m) : x*y ∈ polyPiece D (n+m) := by
  obtain ⟨z, hz, rfl⟩ := D.mem_piece.mp hx
  obtain ⟨w, hw, rfl⟩ := D.mem_piece.mp hy
  exact D.mem_piece.mpr ⟨z*w, (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hz).mul ((mem_homogeneousSubmodule _ _).mp hw)),
    map_mul _ _ _⟩

def polyGrading (h : Quadratic D) : Grading K D.H where
  piece := polyPiece D
  one := D.mem_piece.mpr ⟨1, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one ι K),
    map_one _⟩
  mul := polyPiece_mul
  proj n := (polyProj h n).toAddMonoidHom
  project := polyProj_piece h

theorem polyProj_eventually_zero (x : D.H) :
    ∃ N, ∀ n ≥ N, polyProj h n x = 0 := by
  obtain ⟨z, rfl⟩ := D.cls_surjective x
  refine ⟨z.val.totalDegree + 1, fun n hn => ?_⟩
  rw [polyProj_cls]
  have he : polyCycleProj h n z = 0 := by
    apply Subtype.ext
    change component (n : ℤ) z.val = 0
    rw [component_nat]
    exact homogeneousComponent_eq_zero _ _ hn
  rw [he, map_zero]

include h

theorem polyPiece_finite_bound (S : Submodule K D.H) [Module.Finite K S] :
    ∃ N, ∀ n ≥ N, ∀ x ∈ polyPiece D n, x ∈ S → x = 0 := by
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K S)
  choose r hr using polyProj_eventually_zero h
  refine ⟨t.sup r, fun n hn x hx hs => ?_⟩
  have hle : S ≤ (polyProj h n).ker := by
    rw [← ht]
    exact Submodule.span_le.mpr fun y hy => hr y n ((Finset.le_sup (f := r) hy).trans hn)
  have he : polyProj h n x = 0 := hle hs
  rwa [polyProj_piece h n hx, ite_eq_left rfl] at he

variable [Fintype ι] [DecidableEq ι] [CharP K 2]

/-- The high-degree assertion needs only reducedness off the vertex. -/
theorem poly_high_detection [IsReduced ↥(Puncture D)] :
    ∃ N, ∀ n ≥ N, ∀ x ∈ polyPiece D n, D.eval x = 0 → x = 0 := by
  let := finite_vertex_kernel h
  obtain ⟨N,hN⟩ := polyPiece_finite_bound h
    ((RingHom.ker (Vertex.restrict D)).restrictScalars K)
  refine ⟨N, fun n hn x hx he => hN n hn x hx ?_⟩
  exact (IsNilpotent.map ((D.eval_eq_zero_iff x).mp he) (Vertex.restrict D)).eq_zero

end
end CharTwo.Symbol
