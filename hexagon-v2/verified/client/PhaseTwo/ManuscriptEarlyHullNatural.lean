import PhaseTwo.ManuscriptEarlyHullLift
import PhaseTwo.HeightKernelDifference
import CharTwo.HeightUpper

/-! # Naturality for arbitrary rational module maps in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

/-- Equivariance on geometric points. For the smooth groups of the paper,
`Representation.intertwines_points` gives the equivalent rational condition. -/
def Equivariant (V : G.Representation M) (Z : G.Representation N) (f : M →ₗ[K] N) : Prop :=
  ∀ (g : G.Point K) (x : M), f (V.onPoints g x) = Z.onPoints g (f x)

def UpperSurjective (F : G.Flag) (V : G.Representation M) (Z : G.Representation N)
    (f : M →ₗ[K] N) : Prop :=
  ∀ y : N, (∀ u ∈ F.U, Z.onPoints u y = y) →
    ∃ x : M, (∀ u ∈ F.U, V.onPoints u x = x) ∧ f x = y

def HighestSurjective (d : F.Data) (V : G.Representation M) (Z : G.Representation N)
    (f : M →ₗ[K] N) : Prop :=
  ∀ (a : F.P) (y : N), y ∈ Highest d Z a → ∃ x ∈ Highest d V a, f x = y

variable {f : M →ₗ[K] N} (he : Equivariant V Z f)
include he in
theorem value_map (d : F.Data) (a : F.P) (g : G.Point K) (x : M) :
    f (value d V a g x) = value d Z a g (f x) := by
  rw [value,value,LinearMap.comp_apply,LinearMap.comp_apply,
    (d.split V).natural (d.split Z) f (fun t _ => he t),he]

include he in
theorem single_map {i : Label d m} {v : M} {u : d.nabla i.val}
    (h : Single V i v u x) : Single Z i (f v) u (f x) := by
  refine ⟨(d.split V).level_map (d.split Z) f he h.1,fun j g => ?_⟩
  rw [← value_map he,h.2]
  split <;> simp only [map_smul,map_zero]

def highestMap (d : F.Data) (a : F.P) : Highest d V a →ₗ[K] Highest d Z a :=
  (f.comp (Highest d V a).subtype).codRestrict _ fun v =>
    ⟨⟨Submodule.mem_top,(d.split V).level_map (d.split Z) f he v.property.1.2⟩,
      weight_map (V := V) (Z := Z) (f := f) he v.property.2⟩

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem lemma3_1_natural (i : Label d m) (x : d.W V m) :
    rows red d Z m ⟨_,(d.split V).level_map (d.split Z) f he x.property⟩ i =
      TensorProduct.map LinearMap.id (highestMap he d i.val) (rows red d V m x i) := by
  let _ : Module.Finite K (d.nabla i.val) := (d.orderSectionData red).finite i.val
  apply eval_ext d i.val
  intro g
  rw [← read_apply,read_rows,eval_natural (highestMap he d i.val) f (fun _ => rfl),
    ← read_apply,read_rows]
  exact (value_map he d i.val g x.val).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem upper_proj (d : F.Data) (V : G.Representation M) (a : F.P)
    (h : ∀ u ∈ F.U, V.onPoints u x = x) :
    ∀ u ∈ F.U, V.onPoints u ((d.split V).proj a x) = (d.split V).proj a x := by
  let S : Submodule K M := ⨅ u ∈ F.U, LinearMap.ker (V.onPoints u - LinearMap.id)
  have hm (y : M) : y ∈ S ↔ ∀ u ∈ F.U, V.onPoints u y = y := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.id_apply,sub_eq_zero]
  apply (hm _).mp
  refine (d.split V).proj_mem ?_ ((hm _).mpr h) a
  intro t ht y hy
  apply (hm _).mpr
  intro u hu
  have hg : u*t = t*(t⁻¹*u*t) := by simp [mul_assoc]
  rw [← mul_apply_eq_comp,← map_mul,hg,map_mul,mul_apply_eq_comp,
    (hm _).mp hy _ (d.normalizes_upper t ht u hu)]

include he red in
theorem highest_surjective (d : F.Data) (ho : UpperSurjective F V Z f) :
    HighestSurjective d V Z f := by
  intro a y hy
  obtain ⟨x,hx,rfl⟩ := ho y ((highest_iff red).mp hy).2
  refine ⟨(d.split V).proj a x,(highest_iff red).mpr
    ⟨(d.split V).weight_proj _ _,upper_proj d V a hx⟩,?_⟩
  rw [(d.split V).natural (d.split Z) f (fun t _ => he t)]
  exact (d.split Z).proj_same hy.2

end
end PhaseTwo.Manuscript.Hull
