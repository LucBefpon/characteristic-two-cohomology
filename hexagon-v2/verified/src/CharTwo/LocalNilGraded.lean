import CharTwo.LocalNilLength
import CharTwo.VertexGrading
import CharTwo.VertexCharacters

/-!
# Eventual detection on homogeneous classes

Choose finitely many cycle representatives spanning the nilradical
over the ground field. Their degrees bound the nilpotent classes,
because projection to a homogeneous component preserves boundaries.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
set_option autoImplicit false

variable {K I : Type} [Field K] {D : Differential K (MvPolynomial I K)}

theorem finite_high (h : Vertex.Quadratic D) (M : Ideal D.H) [Module.Finite K M] :
    ∃ N : ℕ, ∀ n > N, ∀ x ∈ D.piece (homogeneousSubmodule I K n), x ∈ M → x = 0 := by
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := K) (M := M)
  choose z hz using fun i => D.cls_surjective (v i).val
  let d (i : Fin m) := (z i).val.totalDegree
  refine ⟨Finset.univ.sup d,fun n hn x hx hx' => ?_⟩
  obtain ⟨y,hy,rfl⟩ := D.mem_piece.mp hx
  let b : M := ⟨D.cls y,hx'⟩
  have hb : b ∈ Submodule.span K (Set.range v) := by rw [hv]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hb
  let Z : D.cycles := ∑ i, c i • z i
  have he : D.cls Z = D.cls y := by
    let f : M →ₗ[K] D.H := ⟨⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    have hh := congrArg f hc
    simp only [map_sum,map_smul] at hh
    simp only [Z,map_sum,map_smul,hz]
    exact hh
  have hz' : homogeneousComponent n Z.val = 0 := by
    change homogeneousComponent n (D.cycles.val _) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : d i < n := (Finset.le_sup hi).trans_lt hn
    rw [map_smul,map_smul,Subalgebra.val_apply,homogeneousComponent_eq_zero _ _ hlt,smul_zero]
  obtain ⟨p,hp⟩ := D.cls_eq_zero_iff.mp (show D.cls (y-Z) = 0 by rw [map_sub,he,sub_self])
  apply D.cls_eq_zero_iff.mpr
  refine ⟨Vertex.component ((n : ℤ)-1) p,?_⟩
  rw [h.d_component,sub_add_cancel,hp,Vertex.component_nat,Subalgebra.coe_sub,map_sub,
    homogeneousComponent_of_mem hy,ite_eq_left rfl,hz',sub_zero]

variable [IsAlgClosed K] [CharP K 2] [Finite I]

theorem nil_finite_points (h : ∀ (x : I → K) (hx : Vertex.ZeroOf D x),
    x ≠ 0 → IsReduced (Vertex.PointLocal hx)) (h₀ : Vertex.ZeroOf D 0) :
    Module.Finite K ↥(nilradical D.H) := by
  let := D.cohomology_finiteType
  apply nil_finite (R := D.H) (K := K) (Vertex.pointEval h₀)
  intro f hf
  obtain ⟨x,hx,rfl⟩ := Vertex.character_point f
  apply h x hx
  rintro rfl
  exact hf rfl

theorem nil_high (h : Vertex.Quadratic D)
    (hl : ∀ (x : I → K) (hx : Vertex.ZeroOf D x), x ≠ 0 → IsReduced (Vertex.PointLocal hx))
    (h₀ : Vertex.ZeroOf D 0) :
    ∃ N : ℕ, ∀ n > N, ∀ x ∈ D.piece (homogeneousSubmodule I K n), IsNilpotent x → x = 0 := by
  let := nil_finite_points hl h₀
  obtain ⟨N,hN⟩ := finite_high h (nilradical D.H)
  exact ⟨N,fun n hn x hx hn' => hN n hn x hx (mem_nilradical.mpr hn')⟩

end
end CharTwo.Local
