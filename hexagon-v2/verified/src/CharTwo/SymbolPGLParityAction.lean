import CharTwo.SymbolPGLParity
import CharTwo.SymbolPGLFibers

/-!
# Scheme invariants for the infinitesimal center

A polynomial algebra on two generators on which the central μ₂
acts by scalar multiplication has exactly the even subalgebra
as its invariants. A single dual-number test checks the reverse
inclusion, even if all field-valued points of μ₂ are trivial.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest Symbol.Jets MvPolynomial
variable {K T R : Type} [Field K] [CharP K 2]
  [CommRing T] [Algebra K T] [CommRing R] [Algebra K R]

def centerFixed (X : (S K).AlgebraAction T) : Subalgebra K T where
  carrier := {x | ∀ (R : Type) [CommRing R] [Algebra K R] (p : T →ₐ[K] R)
    (g : (S K).Point R), (projection K).point g = 1 → X.point p g x = p x}
  algebraMap_mem' c := by intro R _ _ p g _;rw [AlgHom.commutes,AlgHom.commutes]
  zero_mem' := by intro R _ _ p g _;rw [map_zero,map_zero]
  one_mem' := by intro R _ _ p g _;rw [map_one,map_one]
  add_mem' hx hy := by intro R _ _ p g hg;rw [map_add,map_add,hx _ p g hg,hy _ p g hg]
  mul_mem' hx hy := by intro R _ _ p g hg;rw [map_mul,map_mul,hx _ p g hg,hy _ p g hg]

theorem mem_centerFixed (Y : (S K).AlgebraAction T) (x : T) :
    x ∈ centerFixed Y ↔ ∀ (R : Type) [CommRing R] [Algebra K R] (p : T →ₐ[K] R)
      (g : (S K).Point R), (projection K).point g = 1 → Y.point p g x = p x := Iff.rfl

omit [CharP K 2] in
theorem scalar_element (K : Type) [Field K] [Algebra K R] (t : R) (ht : t^2 = 1) :
    ∃ g : (S K).Point R,
      ∀ i j : Fin 2, SL2.points K R g i j = t * (1 : SL2.Mat R) i j := by
  let m := SL2.matrix t 0 0 t (by rw [←pow_two,ht,zero_mul,sub_zero])
  refine ⟨(SL2.points K R).symm m,fun i j => ?_⟩
  rw [MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j
  · exact (mul_one t).symm
  · exact (mul_zero t).symm
  · exact (mul_zero t).symm
  · exact (mul_one t).symm

theorem scalar_in_kernel {t : R} (ht : t^2 = 1) {g : (S K).Point R}
    (he : ∀ i j : Fin 2, SL2.points K R g i j = t * (1 : SL2.Mat R) i j) :
    (projection K).point g = 1 := by
  apply (kernel K g).mpr
  refine ⟨t,⟨ht,he⟩,fun r hr => ?_⟩
  exact (mul_one r).symm.trans (((hr.2 0 0).symm.trans (he 0 0)).trans (mul_one t))

variable (Y : (S K).AlgebraAction T) (j : P K ≃+* T)
    (hc : ∀ c, ∃ d, j (algebraMap K (P K) c) = algebraMap K T d)
    (hs : ∀ (R : Type) [CommRing R] [Algebra K R] (p : T →ₐ[K] R) (g : (S K).Point R) (t : R),
      (∀ i j : Fin 2, SL2.points K R g i j = t * (1 : SL2.Mat R) i j) →
      ∀ i : Fin 2, Y.point p g (j (X i)) = t * p (j (X i)))

include hc hs in
theorem parity_fixed (p : P K) : j p ∈ centerFixed Y ↔ p ∈ E K := by
  have eq (R : Type) [CommRing R] [Algebra K R] (x : T →ₐ[K] R) (g : (S K).Point R) (c : K) :
      Y.point x g (j (algebraMap K (P K) c)) = x (j (algebraMap K (P K) c)) := by
    obtain ⟨d,hd⟩ := hc c
    rw [hd,AlgHom.commutes,AlgHom.commutes]
  rw [mem_centerFixed]
  constructor
  · intro hf
    have hε := Parity.sign_square (K := K) (R := T)
    obtain ⟨g,hg⟩ := scalar_element K _ hε
    let x := DualTest.constant K T
    exact Parity.detected j.toRingHom j.injective ((Y.point x g).toRingHom.comp j.toRingHom)
      (eq _ x g) (hs _ x g _ hg) p (hf _ x g (scalar_in_kernel hε hg))
  intro hp R _ _ x g hg
  obtain ⟨t,⟨ht,he⟩,_⟩ := (kernel K g).mp hg
  exact Parity.even ((Y.point x g).toRingHom.comp j.toRingHom) (x.toRingHom.comp j.toRingHom)
    (eq _ x g) ht (hs _ x g _ he) hp

end
end CharTwo.PGL2
