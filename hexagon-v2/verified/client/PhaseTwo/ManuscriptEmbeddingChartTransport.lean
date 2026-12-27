import PhaseTwo.ManuscriptEmbeddingChartPaths

/-!
# The projective transports are unique up to ground-field scalars
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {f : E →ₐ[K] E} {a c : E}

def Transports.operator (h : Transports M f a) : Module.End K M :=
  (((LinearMap.mul K E a).comp f.toLinearMap).comp M.subtype).codRestrict M
    (fun x => h.2 x x.property)

theorem Transports.operator_apply (h : Transports M f a) (x : M) :
    (h.operator x : E) = a * f x := rfl

theorem Transports.inj (h : Transports M f a) : Function.Injective h.operator :=
  fun _ _ he => Subtype.ext (f.injective (mul_left_cancel₀ h.1 (congrArg Subtype.val he)))

variable [Module.Finite K M]

theorem Transports.surj (h : Transports M f a) : Function.Surjective h.operator :=
  LinearMap.injective_iff_surjective.mp h.inj

theorem Transports.det (h : Transports M f a) : LinearMap.det h.operator ≠ 0 := by
  let e := LinearEquiv.ofBijective h.operator ⟨h.inj,h.surj⟩
  exact left_ne_zero_of_mul (show LinearMap.det h.operator * LinearMap.det e.symm.toLinearMap ≠ 0
    from e.det_mul_det_symm.trans_ne one_ne_zero)

theorem Transports.unique [IsAlgClosed K] (h : Transports M f a) (h1 : (1 : E) ∈ M)
    (hc : ∀ x ∈ M, c * f x ∈ M) : ∃ k : K, c = k • a := by
  have hn : M ≠ ⊥ := fun he => one_ne_zero (M.eq_bot_iff.mp he _ h1)
  have hi : IsIntegral K (c / a) := by
    refine isIntegral_of_smul_mem_submodule M hn (Module.Finite.iff_fg.mp inferInstance) _ ?_
    intro y hy
    obtain ⟨x,hx⟩ := h.surj ⟨y,hy⟩
    have he : a * f x = y := congrArg Subtype.val hx
    rw [←he,smul_eq_mul,←mul_assoc,div_mul_cancel₀ _ h.1]
    exact hc x x.property
  obtain ⟨k,hk⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
    (⟨_,hi⟩ : integralClosure K E)
  have he : algebraMap K E k = c/a := congrArg Subtype.val hk
  exact ⟨k,by rw [Algebra.smul_def,he,div_mul_cancel₀ _ h.1]⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
