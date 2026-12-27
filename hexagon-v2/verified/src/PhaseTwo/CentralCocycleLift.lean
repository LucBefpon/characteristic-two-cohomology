import PhaseTwo.CentralCocycleRows

/-!
# Lifting a regular scalar two-cochain to a bounded family
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem tensor_lift (q : d.SectionData) (z : A ⊗[K] A) :
    ∃ (b : G.Point K → A) (n : ℕ), (∀ g, b g ∈ stage q (n+1)) ∧ RegularFamily G b ∧
      ∀ g x : G.Point K, x.eval (b g) = productMap (g⁻¹).eval x.eval z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨n,hn⟩ := (q.cell.tower q.covers).exhaust v
    refine ⟨fun g => (g⁻¹).eval a • v,n,fun g => (stage q (n+1)).smul_mem _
      (stage_mono q (Nat.le_succ n) hn),fun l => ?_,fun g x => ?_⟩
    · refine ⟨G.σ a * algebraMap K A (l v),fun g => ?_⟩
      rw [map_mul,← Point.inv_eval,AlgHom.commutes,map_smul,smul_eq_mul]
      rfl
    · rw [map_smul,smul_eq_mul,productMap_apply_tmul]
  | add z w hz hw =>
    obtain ⟨b,n,hb,hr,he⟩ := hz
    obtain ⟨b',m,hb',hr',he'⟩ := hw
    refine ⟨fun g => b g + b' g,n+m,fun g => (stage q (n+m+1)).add_mem
      (stage_mono q (by omega) (hb g)) (stage_mono q (by omega) (hb' g)),fun l => ?_,
      fun g x => ?_⟩
    · obtain ⟨a,ha⟩ := hr l
      obtain ⟨a',ha'⟩ := hr' l
      exact ⟨a+a',fun g => by rw [map_add,map_add,ha,ha']⟩
    · rw [map_add,he,he',map_add]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem lifted_defect (hs : G.separating) {b : G.Point K → A}
    {c : G.Point K → G.Point K → K} (he : ∀ g x : G.Point K, x.eval (b g) = c g⁻¹ x)
    (hc : ∀ x y z, c x y + c (x*y) z = c x (y*z) + c y z) : Defect G b c := by
  intro g h
  apply hs
  intro x
  have hL : x.eval (G.regularL g (b h)) = c h⁻¹ (g⁻¹*x) :=
    (G.regular_left (b h) g x).trans (he h (g⁻¹*x))
  rw [map_add,map_add,hL,he,he,mul_inv_rev,AlgHom.commutes,Algebra.algebraMap_self_apply,
    add_comm,hc,add_comm]

end PhaseTwo.CentralCocycle
