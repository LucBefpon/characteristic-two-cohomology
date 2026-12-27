import PhaseTwo.HeightKernelScalar

/-! # Taking the difference of two nested stages -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K M N D : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {P Q : Submodule K M} {P' Q' : Submodule K N}


abbrev Piece (P Q : Submodule K M) := ↥Q ⧸ P.comap Q.subtype

abbrev project (P Q : Submodule K M) : Q →ₗ[K] Piece P Q :=
  (P.comap Q.subtype).mkQ

theorem project_onto (P Q : Submodule K M) : Function.Surjective (project P Q) :=
  (P.comap Q.subtype).mkQ_surjective

theorem project_zero (x : Q) : project P Q x = 0 ↔ x.val ∈ P :=
  Submodule.Quotient.mk_eq_zero _

theorem project_exact (h : P ≤ Q) :
    Function.Exact (Submodule.inclusion h) (project P Q) := by
  rw [LinearMap.exact_iff,Submodule.range_inclusion,project,Submodule.ker_mkQ]

theorem quotient_equiv {f : M →ₗ[K] N} {g : M →ₗ[K] D}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : N ≃ₗ[K] D, ∀ x, e (f x) = g x := by
  let p := LinearMap.liftOfSurjective hf ⟨g,hk.le⟩
  let q := LinearMap.liftOfSurjective hg ⟨f,hk.ge⟩
  have hp (x) : p (f x) = g x := LinearMap.equivOfSurjective_apply hf hk.le
  have hq (x) : q (g x) = f x := LinearMap.equivOfSurjective_apply hg hk.ge
  refine ⟨LinearEquiv.ofLinearMap p q ?_ ?_,hp⟩
  · apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := hg z
    exact (congrArg p (hq x)).trans (hp x)
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := hf z
  exact (congrArg q (hp x)).trans (hq x)

variable {C : Type} [CommRing C] [Algebra K C] [CharP K 2]

theorem piece_untwist (P Q : Submodule K C) :
    ∃ e : Piece (Untwist.sub P) (Untwist.sub Q) ≃+ Piece P Q,
      (∀ x : Untwist.sub Q, e (project _ _ x) = project P Q ⟨x.val.val,x.property⟩) ∧
      ∀ (c : K) x, e (c • x) = c^2 • e x := by
  refine ⟨AddEquiv.refl (Piece P Q),fun _ => rfl,?_⟩
  intro c x
  obtain ⟨x,rfl⟩ := project_onto (Untwist.sub P) (Untwist.sub Q) x
  rw [← map_smul]
  change project P Q ⟨(c • x.val).val,_⟩ = c^2 • project P Q ⟨x.val.val,_⟩
  rw [← map_smul]
  exact congrArg _ (Subtype.ext (Untwist.val_smul c x.val))


end
end PhaseTwo.HeightKernel
