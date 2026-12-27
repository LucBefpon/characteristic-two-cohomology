import CharTwo.LocalPolynomialDimension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Going down from an integral domain to a normal domain

For u in the upper ring, the intermediary R[u] is free over R
by the power basis theorem for a normal base. In this free module
one can cancel a scalar outside a prime modulo the extended prime.
Lying over allows passing to this intermediary at the cost of a
power, which suffices for the prime-ideal argument.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {I R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem coord_mem_map (b : Module.Basis I R A) (p : Ideal R) (u : A) (i : I)
    (hu : u ∈ p.map (algebraMap R A)) : b.coord i u ∈ p := by
  have h : u ∈ p • (⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map]
    exact hu
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr a _
    rw [map_smul]
    exact p.mul_mem_right _ hr
  · intro a c ha hc
    rw [map_add]; exact p.add_mem ha hc

theorem cancel_free [Fintype I] (b : Module.Basis I R A) (p : Ideal R) [hp : p.IsPrime]
    {r : R} (hr : r ∉ p) {u : A} (h : algebraMap R A r * u ∈ p.map (algebraMap R A)) :
    u ∈ p.map (algebraMap R A) := by
  have hc (i : I) : b.repr u i ∈ p := by
    have he := coord_mem_map b p _ i h
    rw [← Algebra.smul_def, map_smul, smul_eq_mul] at he
    exact (hp.mem_or_mem he).resolve_left hr
  rw [← b.sum_repr u]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc i))

/-- Lying over in the radical form. -/
theorem under_radical [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A))
    (p : Ideal R) {u : R} (h : algebraMap R A u ∈ p.map (algebraMap R A)) :
    u ∈ p.radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro q ⟨hp, hq⟩
  have hbot : Ideal.under R (⊥ : Ideal A) ≤ q := by
    rw [Ideal.under, Ideal.comap_bot_of_injective _ hi]; exact bot_le
  obtain ⟨Q, _, _, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q _ hbot
  have hle : p.map (algebraMap R A) ≤ Q := Ideal.map_le_iff_le_comap.mpr (hp.trans he.ge)
  rw [← he]
  exact hle h

variable [IsDomain R] [IsDomain A] [IsIntegrallyClosed R]
    [Module.IsTorsionFree R A] [Algebra.IsIntegral R A]

theorem cancel_extension (p : Ideal R) [hp : p.IsPrime] {r : R} (hr : r ∉ p) {u : A}
    (h : algebraMap R A r * u ∈ p.map (algebraMap R A)) :
    u ∈ (p.map (algebraMap R A)).radical := by
  let B := Algebra.adjoin R ({u} : Set A)
  let y : B := ⟨u, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let b := (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := R) u)).basis
  let := Algebra.IsIntegral.tower_top R (S := B) (T := A)
  have he : (p.map (algebraMap R B)).map (algebraMap B A) = p.map (algebraMap R A) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hu : algebraMap B A (algebraMap R B r * y) ∈
      (p.map (algebraMap R B)).map (algebraMap B A) := by
    rw [he, map_mul, ← IsScalarTower.algebraMap_apply]
    exact h
  obtain ⟨n, hn⟩ := under_radical (R := B) (A := A) Subtype.val_injective _ hu
  rw [mul_pow, ← map_pow] at hn
  have hv := cancel_free b p (fun h' => hr (hp.mem_of_pow_mem n h')) hn
  have hw := Ideal.mem_map_of_mem (algebraMap B A) hv
  rw [he, map_pow] at hw
  exact ⟨n,hw⟩

def outsideProduct (p : Ideal R) [hp : p.IsPrime] (Q : Ideal A) [hQ : Q.IsPrime] : Submonoid A where
  carrier := {x | ∃ r ∉ p, ∃ u ∉ Q, algebraMap R A r * u = x}
  one_mem' := ⟨1,hp.one_notMem,1,hQ.one_notMem,by rw [map_one, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨r,hr,u,hu,rfl⟩ ⟨s,hs,v,hv,rfl⟩
    exact ⟨r*s,hp.mul_notMem hr hs,u*v,hQ.mul_notMem hu hv,
      by rw [map_mul, mul_mul_mul_comm]⟩

theorem going_down (p : Ideal R) [hp : p.IsPrime] (Q : Ideal A) [hQ : Q.IsPrime]
    (h : p ≤ Ideal.under R Q) : ∃ P : Ideal A, P.IsPrime ∧ P ≤ Q ∧ Ideal.under R P = p := by
  have hle : p.map (algebraMap R A) ≤ Q := Ideal.map_le_iff_le_comap.mpr h
  have hd : Disjoint (↑(p.map (algebraMap R A)) : Set A) (outsideProduct p Q) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨r,hr,u,hu,rfl⟩
    obtain ⟨n,hn⟩ := cancel_extension p hr hx
    exact hu (hQ.mem_of_pow_mem n (hle hn))
  obtain ⟨P,hP,hpP,hdis⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  rw [Set.disjoint_left] at hdis
  refine ⟨P,hP, ?_, le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hpP)⟩
  · intro u hu
    by_contra hn
    exact hdis hu ⟨1,hp.one_notMem,u,hn,by rw [map_one,one_mul]⟩
  · intro r hr
    by_contra hn
    exact hdis hr ⟨r,hn,1,hQ.one_notMem,by rw [mul_one]⟩

end
end CharTwo.Local
