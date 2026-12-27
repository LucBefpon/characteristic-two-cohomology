import PhaseTwo.ManuscriptSquaresMotion

/-!
# Extending a correction at the identity to a whole closed subgroup scheme

A linear correction is a vector field with values in the defining ideal
which induces multiplication by a given function on the conormal module.
Translation makes the ideal of such functions equal to the unit ideal as
soon as one of them is nonzero at the identity.
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

def Correct (I : Ideal A) (u : A) (D : A →ₗ[K] A) : Prop :=
  (∀ a b, D (a*b) = a * D b + b * D a) ∧ (∀ a, D a ∈ I) ∧
    ∀ a ∈ I, D a - u*a ∈ I^2

def good (K : Type) [Field K] [Algebra K A] (I : Ideal A) : Ideal A where
  carrier := {u | ∃ D : A →ₗ[K] A, Correct I u D}
  zero_mem' := ⟨0,fun _ _ => by simp,fun _ => I.zero_mem,fun _ _ => by simp⟩
  add_mem' := by
    rintro u v ⟨D,hD,hI,h⟩ ⟨E,hE,hJ,h'⟩
    refine ⟨D+E,fun a b => ?_,fun a => I.add_mem (hI a) (hJ a),fun a ha => ?_⟩
    · simp only [LinearMap.add_apply,hD,hE]
      ring
    rw [LinearMap.add_apply,add_mul,add_sub_add_comm]
    exact (I^2).add_mem (h a ha) (h' a ha)
  smul_mem' := by
    rintro c u ⟨D,hD,hI,h⟩
    refine ⟨c • D,fun a b => ?_,fun a => I.smul_mem c (hI a),fun a ha => ?_⟩
    · simp only [LinearMap.smul_apply,smul_eq_mul,hD]
      ring
    simp only [LinearMap.smul_apply,smul_eq_mul,mul_assoc,← mul_sub]
    exact (I^2).mul_mem_left c (h a ha)

theorem ideal_good (K : Type) [Field K] [Algebra K A] (I : Ideal A) : I ≤ good K I := by
  intro u hu
  refine ⟨0,fun _ _ => by simp,fun _ => I.zero_mem,fun a ha => ?_⟩
  rw [LinearMap.zero_apply,zero_sub,pow_two]
  exact Submodule.neg_mem _ (Ideal.mul_mem_mul hu ha)

theorem translate (U : G.SubgroupEquations) {g : G.Point K} (hg : g ∈ U.points K)
    {a : A} (ha : a ∈ U.ideal) : G.rightPull g a ∈ U.ideal := by
  have h := (U.points _).mul_mem U.universal (U.extend (Algebra.ofId K U.Coord) g hg)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (Point.extend U.π (G.generic * base A g)).eval a = 0
  rw [map_mul,extend_generic,extend_base]
  exact (U.test _ _).mp h ha

theorem translate_square (U : G.SubgroupEquations) {g : G.Point K} (hg : g ∈ U.points K)
    {a : A} (ha : a ∈ U.ideal^2) : G.rightPull g a ∈ U.ideal^2 := by
  rw [pow_two] at ha ⊢
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    rw [map_mul]
    exact Ideal.mul_mem_mul (translate U hg hx) (translate U hg hy)
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem translate_good (U : G.SubgroupEquations) {g : G.Point K} (hg : g ∈ U.points K)
    {a : A} (ha : a ∈ good K U.ideal) : G.rightPull g a ∈ good K U.ideal := by
  obtain ⟨D,hD,hI,h⟩ := ha
  let E := (G.rightPull g).toLinearMap.comp (D.comp (G.rightPull g⁻¹).toLinearMap)
  have hi (x : A) : G.rightPull g (G.rightPull g⁻¹ x) = x := by
    rw [← AlgHom.comp_apply,← G.rightPull_mul,mul_inv_cancel,G.rightPull_one,AlgHom.id_apply]
  refine ⟨E,fun x y => ?_,fun b => translate U hg (hI _),fun b hb => ?_⟩
  · simp only [E,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,hD,map_add,hi]
  have hh := translate_square U hg (h _ (translate U ((U.points K).inv_mem hg) hb))
  rw [map_sub,map_mul,hi] at hh
  exact hh

theorem global [Algebra.FiniteType K A] [IsAlgClosed K] (U : G.SubgroupEquations)
    {u : A} (hu : u ∈ good K U.ideal) (hne : G.ε u ≠ 0) : (1 : A) ∈ good K U.ideal := by
  by_contra h
  obtain ⟨I,hI,hm⟩ := Ideal.exists_le_maximal (good K U.ideal)
    (fun he => h (by rw [he]; exact Submodule.mem_top))
  obtain ⟨χ,hχ⟩ := Vertex.maximal_character K I
  let g : G.Point K := ⟨χ⟩
  have hg : g ∈ U.points K := (U.test _ _).mpr (by
    change U.ideal ≤ RingHom.ker χ
    rw [hχ]
    exact (ideal_good K _).trans hm)
  have hz : g.eval (G.rightPull g⁻¹ u) = 0 := by
    change χ _ = 0
    apply RingHom.mem_ker.mp
    rw [hχ]
    exact hm (translate_good U ((U.points K).inv_mem hg) hu)
  have he : g.eval (G.rightPull g⁻¹ u) = (g*g⁻¹).eval u := G.regular_right _ _ _
  rw [he,mul_inv_cancel] at hz
  exact hne hz

end
end PhaseTwo.ManuscriptCentral
