import PhaseTwo.ManuscriptDegreesSquares
import CharTwo.Gorenstein

/-! # Artinian Gorenstein parameter quotients via the multiplication pairing -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

open CharTwo.Bar

theorem self_injective [Module.Finite K S] (f : S →ₗ[K] K)
    (h : ∀ x, (∀ y, f (x*y) = 0) → x = 0) : Bar.IsInjectiveModule S S := by
  let T := Coind.adjoint (A := S) f
  have hi : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    apply h
    intro y
    rw [mul_comm]
    change T x y = 0
    rw [LinearMap.mem_ker.mp hx,Coind.zero_apply]
  let : Module.Finite K (Coind K S K) := inferInstanceAs (Module.Finite K (S →ₗ[K] K))
  have hd : Module.finrank K S = Module.finrank K (Coind K S K) :=
    (@Subspace.dual_finrank_eq K S _ _ _).symm
  have ho : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.restrictScalars K) hd).mp hi
  let e := LinearEquiv.ofBijective T ⟨hi,ho⟩
  intro U W _ _ _ _ j hj g
  obtain ⟨u,hu⟩ := Coind.injective K S K j hj (T.comp g)
  refine ⟨e.symm.toLinearMap.comp u,LinearMap.ext fun x => ?_⟩
  exact (congrArg e.symm (LinearMap.congr_fun hu x)).trans (e.symm_apply_apply (g x))

theorem artinian_gorenstein {n N : ℕ} (hs : System K H n ℓ) (hp : PairingAt K ℓ H N) :
    IsArtinianRing (S ⧸ generated ℓ Finset.univ) ∧ Gorenstein (S ⧸ generated ℓ Finset.univ) := by
  let I := generated ℓ Finset.univ
  let : Module.Finite K (S ⧸ I) := finite_residue_of_finite hs.finite
  refine ⟨isArtinianRing_iff.mpr (isArtinian_of_tower K inferInstance),
    isNoetherianRing_iff.mpr (isNoetherian_of_tower K inferInstance),0,?_⟩
  obtain ⟨f,hf,_,h⟩ := hp
  let t := (I.restrictScalars K).liftQ f fun x hx => hf x hx
  apply self_injective t
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h x fun y => hz (Ideal.Quotient.mk I y))

end Generic

end
end PhaseTwo.ManuscriptDegrees
