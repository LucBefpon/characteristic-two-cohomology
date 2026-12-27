import CharTwo.ExampleSp4Iso
import CharTwo.VertexMatrixConeJets

/-! # Example 12.3, elimination and minimality

Order the variables as v₁, v₂, v₃, v₄, p₁₂, p₁₃, p₁₄, p₂₃, p₂₄.
The relation p₃₄ = p₁₂ is incorporated in the polynomial map.
We give its kernel and prove irredundancy on both sides of the presentation.
-/

namespace PhaseTwo.ManuscriptLate.SpFour
noncomputable section
open CharTwo CharTwo.Sp4 CharTwo.AffineGroup CharTwo.AffineGroup.DualTest
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 950000

variable (K : Type) [Field K]
variable {R : Type} [CommRing R]

def generators : Fin 9 → B' K :=
  ![vB K 0,vB K 1,vB K 2,vB K 3,pB K 0 1,pB K 0 2,pB K 0 3,pB K 1 2,pB K 1 3]

def equations (x : Fin 9 → R) : Fin 5 → R :=
  ![x 0*x 7 + x 1*x 5 + x 2*x 4,
    x 0*x 8 + x 1*x 6 + x 3*x 4,
    x 0*x 4 + x 2*x 6 + x 3*x 5,
    x 1*x 4 + x 2*x 8 + x 3*x 7,
    x 4*x 4 + x 5*x 8 + x 6*x 7]

abbrev P := MvPolynomial (Fin 9) K

def relations : Fin 5 → P K := equations X

def ideal : Ideal (P K) := Ideal.span (Set.range (relations K))

def present : P K →ₐ[K] B' K := aeval (generators K)

theorem eval_relations [Algebra K R] (x : Fin 9 → R) (i : Fin 5) :
    aeval x (relations K i) = equations x i := by
  fin_cases i <;> simp [relations,equations]

variable [CharP K 2]

theorem generators_satisfy (i : Fin 5) : equations (generators K) i = 0 := by
  fin_cases i
  · exact B'_cubic_012 K
  · exact B'_cubic_013 K
  · have h := B'_cubic_023 K
    rw [← pB_01_eq_23 K] at h
    exact h
  · have h := B'_cubic_123 K
    rw [← pB_01_eq_23 K] at h
    exact h
  · have h := B'_quartic K
    rw [← pB_01_eq_23 K] at h
    exact h

private def vector (x : Fin 9 → R) : Fin 4 → R := ![x 0,x 1,x 2,x 3]

private def pairs (x : Fin 9 → R) : Fin 4 → Fin 4 → R :=
  ![![0,x 4,x 5,x 6],![x 4,0,x 7,x 8],![x 5,x 7,0,x 4],![x 6,x 8,x 4,0]]

def atPoint [Algebra K R] (x : Fin 9 → R) (h : ∀ i, equations x i = 0) :
    B' K →ₐ[K] R :=
  liftB' K (vector x) (pairs x) (CharTwo.twice K (x 4)) (h 0) (h 1) (h 2) (h 3) (h 4)

theorem atPoint_generators [Algebra K R] (x : Fin 9 → R) (h : ∀ i, equations x i = 0)
    (i : Fin 9) : atPoint K x h (generators K i) = x i := by
  fin_cases i
  · exact liftB'_vB K _ _ _ _ _ _ _ _ 0
  · exact liftB'_vB K _ _ _ _ _ _ _ _ 1
  · exact liftB'_vB K _ _ _ _ _ _ _ _ 2
  · exact liftB'_vB K _ _ _ _ _ _ _ _ 3
  · exact liftB'_pB K _ _ _ _ _ _ _ _ (i := 0) (j := 1) (by decide)
  · exact liftB'_pB K _ _ _ _ _ _ _ _ (i := 0) (j := 2) (by decide)
  · exact liftB'_pB K _ _ _ _ _ _ _ _ (i := 0) (j := 3) (by decide)
  · exact liftB'_pB K _ _ _ _ _ _ _ _ (i := 1) (j := 2) (by decide)
  · exact liftB'_pB K _ _ _ _ _ _ _ _ (i := 1) (j := 3) (by decide)

private theorem of_variable (i : GenIdx) :
    ∃ j : Fin 9, presMk K (X i) = generators K j := by
  rcases i with i | ⟨⟨i,j⟩,h⟩
  · fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have he : X (Sum.inr (⟨(i,j),h⟩ : Edge4)) = pGen K i j := by
    rw [pGen,dite_eq_left h]
  rw [he]
  clear he
  change ∃ k, pB K i j = generators K k
  fin_cases i <;> fin_cases j <;> try exact (False.elim (by revert h; decide))
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨4,(pB_01_eq_23 K).symm⟩

theorem present_surjective : Function.Surjective (present K) := by
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (presIdeal K) y
  change ∃ f, present K f = presMk K p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,by rw [C_eq_algebraMap,C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,by rw [map_add,map_add,hf,hg]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨j,hj⟩ := of_variable K i
    exact ⟨f * X j,by rw [map_mul,map_mul,hf,hj,present,aeval_X]⟩

theorem present_kernel : RingHom.ker (present K) = ideal K := by
  let π := Ideal.Quotient.mkₐ K (ideal K)
  let x (i : Fin 9) := π (X i)
  have e : aeval x = π := MvPolynomial.algHom_ext fun i => aeval_X _ _
  have hx (i : Fin 5) : equations x i = 0 := by
    rw [← eval_relations K,e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have he : (atPoint K x hx).comp (present K) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,present,aeval_X,atPoint_generators]
  apply le_antisymm
  · intro f hf
    have hz : present K f = 0 := hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π f = 0
    rw [← he,AlgHom.comp_apply,hz,map_zero]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change aeval (generators K) (relations K i) = 0
  rw [eval_relations,generators_satisfy]

private def probe : Fin 5 → Fin 9 → K :=
  ![![0,1,0,0,0,1,0,0,0],
    ![0,1,0,0,0,0,1,0,0],
    ![0,0,1,0,0,0,1,0,0],
    ![0,0,1,0,0,0,0,0,1],
    ![0,0,0,0,0,1,0,0,1]]

omit [CharP K 2] in
private theorem probe_eq (i j : Fin 5) :
    equations (probe K i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [equations,probe]

omit [CharP K 2] in
/-- Removing any one of the five equations strictly decreases the ideal. -/
theorem relations_minimal (i : Fin 5) :
    relations K i ∉ Ideal.span (relations K '' {j | j ≠ i}) := by
  let f : P K →ₐ[K] K := aeval (probe K i)
  have h (j : Fin 5) : f (relations K j) = if i = j then 1 else 0 :=
    (eval_relations K (probe K i) j).trans (probe_eq K i j)
  have le : Ideal.span (relations K '' {j | j ≠ i}) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (h j).trans (ite_eq_right (Ne.symm hj))
  intro hi
  have hz : f (relations K i) = 0 := le hi
  rw [h,ite_eq_left rfl] at hz
  exact one_ne_zero hz

private theorem vanishing {x : Fin 9 → R} (h : ∀ i j, x i * x j = 0) (i : Fin 5) :
    equations x i = 0 := by
  fin_cases i <;> simp [equations,h]

/-- Dual-number points separate each variable from the subalgebra
generated by the other eight, including the surviving paired entry. -/
theorem generators_minimal (i : Fin 9) :
    generators K i ∉ Algebra.adjoin K (generators K '' {j | j ≠ i}) := by
  let x (j : Fin 9) := if j = i then epsilon K else 0
  have hx : ∀ j, equations x j = 0 := by
    apply vanishing
    intro a b
    dsimp only [x]
    split <;> split <;> simp only [epsilon_square,zero_mul,mul_zero]
  let y (_ : Fin 9) := (0 : Symbol.Jets.Trunc K 2)
  have hy : ∀ j, equations y j = 0 := vanishing (fun _ _ => zero_mul _)
  let f := atPoint K x hx
  let g := atPoint K y hy
  have eq (a : B' K) (ha : a ∈ Algebra.adjoin K (generators K '' {j | j ≠ i})) :
      f a = g a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j,hj,rfl⟩ := ha
      exact (atPoint_generators K x hx j).trans ((ite_eq_right hj).trans
        (atPoint_generators K y hy j).symm)
    | algebraMap k => rw [AlgHom.commutes,AlgHom.commutes]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  intro hi
  have he : x i = y i := (atPoint_generators K x hx i).symm.trans
    ((eq _ hi).trans (atPoint_generators K y hy i))
  dsimp only [x,y] at he
  rw [ite_eq_left rfl] at he
  have hs := congrArg (slope K K) he
  change slope K K (Symbol.Jets.cut K 2 Polynomial.X) = _ at hs
  rw [slope_cut,Polynomial.coeff_X_one,map_zero] at hs
  exact one_ne_zero hs

end
end PhaseTwo.ManuscriptLate.SpFour
