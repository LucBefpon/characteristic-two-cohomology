import PhaseTwo.ABDegreeIntersect
import PhaseTwo.ABDegreeLine

/-! # Costandard quotients compatible with a linear projector -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


/-- An equivariant idempotent on the ambient representation with image S
on U. It need not preserve the individual stages of a filtration of U. -/
structure Retracts (V : L.Representation M) (e : M →ₗ[K] M) (S U : Submodule K M) : Prop where
  le : S ≤ U
  mem : ∀ x ∈ U, e x ∈ S
  fixes : ∀ x ∈ S, e x = x
  idem : ∀ x, e (e x) = e x
  act : ∀ g x, e (V.onPoints g x) = V.onPoints g (e x)

variable {e : M →ₗ[K] M}
omit [Infinite K] in
theorem Retracts.stable (r : Retracts V e S U) (hu : Weights.Stable V.onPoints U) :
    Weights.Stable V.onPoints S := by
  intro g x hx
  have h := r.mem _ (hu g x (r.le hx))
  rwa [r.act,r.fixes _ hx] at h

def Adapted {N : Type} [AddCommGroup N] [Module K N] (e : M →ₗ[K] M) (f : M →ₗ[K] N) : Prop :=
  (∀ x, f (e x) = f x) ∨ (∀ x, f (e x) = 0)

omit [Infinite K] in
theorem Retracts.functional (r : Retracts V e S U) {y : M} (hy : y ≠ 0) :
    ∃ f : M →ₗ[K] K, f y = 1 ∧ Adapted e f := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hy
  by_cases h : e y = 0
  · refine ⟨f - f.comp e,?_,Or.inr (fun x => ?_)⟩
    · rw [LinearMap.sub_apply,LinearMap.comp_apply,h,map_zero,hf,sub_zero]
    · rw [LinearMap.sub_apply,LinearMap.comp_apply,r.idem,sub_self]
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one K h
  exact ⟨g.comp e,hg,Or.inl fun x => congrArg g (r.idem x)⟩

theorem Retracts.adapted (r : Retracts V e S U) (d : F.Data) (μ : F.P)
    {f : M →ₗ[K] K} (ha : Adapted e f) : Adapted e ((d.split V).matrix f μ) := by
  have h (x : M) (g : L.Point K) : (d.split V).matrix f μ (e x) g =
      f (e ((d.split V).proj μ (V.onPoints g⁻¹ x))) := by
    rw [Weights.Split.matrix_apply,← r.act,
      (d.split V).natural (d.split V) e (fun t _ => r.act t)]
  rcases ha with he | he
  · exact Or.inl fun x => funext fun g => (h x g).trans (he _)
  exact Or.inr fun x => funext fun g => (h x g).trans (he _)

theorem stable_kernel (d : F.Data) (V : L.Representation M) (μ : F.P) (f : M →ₗ[K] K) :
    Weights.Stable V.onPoints (LinearMap.ker ((d.split V).matrix f μ)) := by
  intro g x hx
  refine LinearMap.mem_ker.mpr (funext fun y => ?_)
  rw [Full.matrix_translate,LinearMap.mem_ker.mp hx]
  rfl

omit [Infinite K] in
theorem Retracts.intersect (r : Retracts V e S U) {N : Type} [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (h : Adapted e f) :
    Retracts V e (S ⊓ LinearMap.ker f) (U ⊓ LinearMap.ker f) := by
  refine ⟨inf_le_inf_right _ r.le,fun x hx => ⟨r.mem x hx.1,?_⟩,
    fun x hx => r.fixes x hx.1,r.idem,r.act⟩
  apply LinearMap.mem_ker.mpr
  rcases h with ha | ha
  · exact (ha x).trans (LinearMap.mem_ker.mp hx.2)
  exact ha x

theorem Retracts.link (r : Retracts V e S U)
    (hs : Weights.Stable V.onPoints U) (down : (d.split V).Lowers)
    (hU : U ≤ d.W V (d.height μ)) (hd : d.Dominant μ) {f : M →ₗ[K] K}
    (ha : Adapted e ((d.split V).matrix f μ))
    (ho : ∀ y : d.nabla μ, ∃ x ∈ U, (d.split V).matrix f μ x = y.val) :
    Link d V (S ⊓ LinearMap.ker ((d.split V).matrix f μ)) S := by
  let m := (d.split V).matrix f μ
  refine ⟨inf_le_left,r.stable hs,?_⟩
  rcases ha with h | h
  · let q : S →ₗ[K] d.nabla μ := (m.domRestrict S).codRestrict _
      (fun x => Full.matrix_mem down f (hU (r.le x.property)))
    refine Or.inr ⟨μ,hd,q,?_,?_,?_⟩
    · intro y
      obtain ⟨x,hx,hxy⟩ := ho y
      exact ⟨⟨e x,r.mem x hx⟩,Subtype.ext ((h x).trans hxy)⟩
    · intro x
      exact ⟨fun hx => ⟨x.property,LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩,
        fun hx => Subtype.ext (LinearMap.mem_ker.mp hx.2)⟩
    intro g x
    exact Subtype.ext (funext fun y => Full.matrix_translate d V f μ x.val g y)
  refine Or.inl (inf_eq_left.mpr (fun x hx => ?_))
  exact LinearMap.mem_ker.mpr (by simpa only [r.fixes x hx] using h x)


end
end PhaseTwo.ABDegree
