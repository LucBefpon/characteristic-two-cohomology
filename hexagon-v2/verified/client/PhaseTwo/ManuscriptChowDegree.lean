import PhaseTwo.ManuscriptChowMap
import PhaseTwo.ManuscriptChowResidue

/-!
# Parity under rational equivalence with full fiber multiplicities
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Algebra F A] [Algebra F[X] A] [IsScalarTower F F[X] A]
    {a b : F} {s : Fin 4 → A} {j : A} {D : Subalgebra F[X] A}

theorem Model.compare [CharP F 2] (m : Model s j D)
    (ha : PurelyInsepQuadFormAniso a b) (hs : threefold a b s = 0)
    (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s))
    (c : F) (hc : c = 0 ∨ c = 1) [Module.Finite F (Fiber D c)] :
    ∃ n : ℕ, Even n ∧ finrank F (Fiber D c) = finrank F (Fiber A c) + n := by
  let f := restrictFiber D c
  let N : Submodule D (Fiber D c) := (RingHom.ker f).restrictScalars D
  let : Module.Finite F N :=
    Module.Finite.of_injective (N.subtype.restrictScalars F) Subtype.val_injective
  have hn : EvenSupport F D N := by
    intro P hP hfin y hy
    have ht := hy (algebraMap F[X] D (X - C c))
      (Subtype.ext (fiber_annihilated _ y.val))
    apply m.infinity ha hs c hc P ht
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y.val
    obtain ⟨n,hpow⟩ := m.kernel hg c (x := x) (by rw [hx];exact y.property)
    apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) n
    apply hy
    apply Subtype.ext
    change (⟨j,m.one⟩ : D)^n • y.val = (0 : Fiber D c)
    rw [← hx,Algebra.smul_def]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow
  have e := f.toLinearMap.quotKerEquivOfSurjective (m.surjective hg c hc)
  have hd := f.toLinearMap.ker.finrank_quotient_add_finrank
  rw [e.finrank_eq] at hd
  exact ⟨_,hn.even,hd.symm⟩

theorem family_parity [Infinite F] [CharP F 2] [Module.IsTorsionFree F[X] A]
    (h : ∀ x : A, IsAlgebraic F[X] x)
    (ha : PurelyInsepQuadFormAniso a b) (hs : threefold a b s = 0)
    (hg : ∀ x, x ∈ Algebra.adjoin F[X] (Set.range s)) :
    finrank F (Fiber A (0 : F)) % 2 = finrank F (Fiber A (1 : F)) % 2 := by
  obtain ⟨j,D,m⟩ := model h s
  let := m.finite
  obtain ⟨h₀,h₁,he⟩ := fiber_dimensions F D
  obtain ⟨n,⟨k,hk⟩,hn⟩ := m.compare ha hs hg 0 (Or.inl rfl)
  obtain ⟨u,⟨l,hl⟩,hu⟩ := m.compare ha hs hg 1 (Or.inr rfl)
  omega

end
end PhaseTwo.ManuscriptChow
