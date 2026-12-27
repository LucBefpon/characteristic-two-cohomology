import CharTwo.VertexHeightGenerators
import CharTwo.VertexWeightedSystem

/-!
# Homogeneous normalization lifts through a height filtration

Independent monomials remain independent after lifting parameters.
Finitely many homogeneous module generators still span after lifting
them. In particular, equality of dimensions in this step does not
require a Cohen–Macaulay assumption.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {H : ℤ → C → Prop} {J : Increasing K R}
    {E : Height K J H} {d : ℕ} {r : σ → C} {s : σ → R}

theorem monomial_word (r : σ → C) (a : σ →₀ ℕ) (c : K) :
    aeval r (monomial a c) = c • word r (fun _ : Unit => 1) ((),a) := by
  simpa only [mul_one] using word_smul r (fun _ : Unit => 1) () a c

theorem eval_injective_iff (r : σ → C) :
    Function.Injective (aeval (R := K) r) ↔
      LinearIndependent K (fun a : σ →₀ ℕ => word r (fun _ : Unit => 1) ((),a)) := by
  classical
  rw [linearIndependent_iff']
  constructor
  · intro h S c hc a ha
    have he : ∑ i ∈ S, (monomial i (c i) : Poly σ K) = 0 := by
      apply h
      rw [map_sum,map_zero]
      simpa only [monomial_word] using hc
    have hh := congrArg (fun p : Poly σ K => p.coeff a) he
    change (∑ i ∈ S, (monomial i (c i) : Poly σ K)).coeff a = 0 at hh
    simpa only [coeff_sum,coeff_monomial,Finset.sum_ite_eq',ite_eq_left ha] using hh
  intro h
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply MvPolynomial.ext
  intro a
  by_cases ha : a ∈ p.support
  · have he := (congrArg (aeval r) p.as_sum).symm.trans hp
    rw [map_sum] at he
    simp only [monomial_word] at he
    exact h p.support (fun i => p.coeff i) he a ha
  exact notMem_support_iff.mp ha

theorem finite_of_span [Fintype B] (s : σ → R) (u : B → R)
    (h : Submodule.span K (Set.range (word s u)) = ⊤) :
    (aeval (R := K) s).toRingHom.Finite := by
  classical
  let := (aeval (R := K) s).toRingHom.toAlgebra
  let : IsScalarTower K (Poly σ K) R := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) s).commutes c).symm)
  let V := Submodule.span (Poly σ K) (Set.range u)
  have he : Submodule.span K (Set.range (word s u)) ≤ V.restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,a⟩,rfl⟩
    have hm : (monomial a (1 : K) : Poly σ K) • u b ∈ V :=
      V.smul_mem _ (Submodule.subset_span (Set.mem_range_self b))
    rw [Algebra.smul_def] at hm
    change aeval s (monomial a (1 : K)) * u b ∈ V at hm
    rw [word_smul,one_smul] at hm
    exact hm
  change Module.Finite (Poly σ K) R
  refine ⟨Finset.univ.image u,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  rw [h] at he
  exact top_unique fun _ hx => he hx

variable [Fintype σ] (P : System K H d r) (hs : ∀ i, E.A.Rep d (r i) (s i))

include P hs in
omit [Fintype σ] in
theorem injective : Function.Injective (aeval (R := K) s) := by
  have U : E.Lifts d (fun _ : Unit => 0) r (fun _ => 1) s (fun _ => 1) :=
    ⟨hs,fun _ => ⟨J.one,J.term_one.trans (map_one _).symm⟩⟩
  rw [eval_injective_iff]
  exact E.independent (w := fun a => weight d (fun _ : Unit => 0) ((),a))
    (fun a => U.term ((),a)) ((eval_injective_iff _).mp P.injective)

include P hs in
theorem finite [DecidableEq σ] (G : Grading (algebraMap K C) H) :
    (aeval (R := K) s).toRingHom.Finite := by
  let := P.finite_residue
  obtain ⟨n,hn⟩ := G.quotient_bound P.degree
  obtain ⟨B,hB,g,w,_,hg,_,hgen⟩ := bounded_residue G hn
  choose u hu using fun b => E.representative (hg b)
  have U : E.Lifts d w r g s u := ⟨hs,hu⟩
  apply finite_of_span s u
  exact E.spans G U.term (word_grade G P.degree hg) (span_of_residue G P.pos P.degree hg hgen)

end CharTwo.Vertex.Transfer.Height
