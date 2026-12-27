import CharTwo.VertexFreeCoordinates
import CharTwo.VertexDirections

/-!
# The polynomial module and its multiplication pairing

For a finite homogeneous basis, the coordinate maps are linear over the
polynomial ring on the parameters. In a domain the multiplication pairing
followed by any one coordinate detects nonzero elements. Integrality
supplies the required nonzero multiple in the polynomial subring.
-/

noncomputable section
namespace CharTwo.Vertex.Free.Presentation

open MvPolynomial Regular
set_option autoImplicit false

variable {σ K R B : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ] [Fintype B]
  {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
  (P : Presentation K H d w r g)

theorem coord_mul_eval (b : B) (f : Poly σ K) (x : R) :
    P.coord b (aeval r f * x) = f * P.coord b x := by
  classical
  rw [← P.combine_coord x]
  change P.coord b (aeval r f * ∑ j, aeval r (P.coord j x) * g j) = _
  rw [Finset.mul_sum,map_sum,P.coord_combine]
  simp only [← mul_assoc,← map_mul (aeval r),P.coord_eval,Fintype.sum_ite_eq]

section

variable [Algebra (Poly σ K) R] (hm : ∀ f : Poly σ K, algebraMap (Poly σ K) R f = aeval r f)

/-- An individual coefficient as a map over the polynomial ring. -/
def linearCoord (P : Presentation K H d w r g)
    (hm : ∀ f : Poly σ K, algebraMap (Poly σ K) R f = aeval r f) (b : B) :
    R →ₗ[Poly σ K] Poly σ K where
  toFun := P.coord b
  map_add' := map_add _
  map_smul' p x := by
    change P.coord b (p • x) = p * P.coord b x
    rw [Algebra.smul_def,hm,P.coord_mul_eval]

omit [Fintype σ] in
include hm in
theorem smul_sum (g : B → R) (f : B → Poly σ K) :
    ∑ b, f b • g b = combine (algebraMap K R) r g f := by
  change _ = ∑ b, aeval r (f b) * g b
  exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def,hm]

include P hm in
theorem linear_independent : LinearIndependent (Poly σ K) g := by
  rw [Fintype.linearIndependent_iff]
  intro f hf b
  rw [smul_sum hm] at hf
  exact (P.coord_combine f b).symm.trans (by rw [hf,map_zero])

include P hm in
theorem spans : ⊤ ≤ Submodule.span (Poly σ K) (Set.range g) := by
  intro x _
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun b => P.coord b x,?_⟩
  rw [smul_sum hm,P.combine_coord]

def moduleBasis (P : Presentation K H d w r g)
    (hm : ∀ f : Poly σ K, algebraMap (Poly σ K) R f = aeval r f) :
    Module.Basis B (Poly σ K) R :=
  Module.Basis.mk (P.linear_independent hm) (P.spans hm)

theorem moduleBasis_apply (b : B) : P.moduleBasis hm b = g b :=
  congrFun (Module.Basis.coe_mk (P.linear_independent hm) (P.spans hm)) b

end

include P in
theorem finite : (aeval (R := K) r).toRingHom.Finite := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  exact Module.Finite.of_basis (P.moduleBasis (fun _ => rfl))

theorem pairing_zero [IsDomain R] (b : B) (x : R)
    (hx : ∀ j, P.coord b (x * g j) = 0) : x = 0 := by
  classical
  by_contra hn
  obtain ⟨f,hf,a,ha⟩ := Normalize.norm_relation _ P.finite hn
  change aeval r f = x * a at ha
  have hz (y : R) : P.coord b (x*y) = 0 := by
    rw [← P.combine_coord y]
    change P.coord b (x * ∑ j, aeval r (P.coord j y) * g j) = 0
    rw [Finset.mul_sum,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_left_comm x,P.coord_mul_eval,hx,mul_zero]
  have he := hz (a*g b)
  rw [← mul_assoc,← ha,P.coord_eval,ite_eq_left rfl] at he
  exact hf he

end CharTwo.Vertex.Free.Presentation
