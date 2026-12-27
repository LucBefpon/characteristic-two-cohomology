import PhaseTwo.ManuscriptOrbitSmoothInvariants
import PhaseTwo.OrbitFieldGradedLocalSmooth

/-!
# Counting independent directions in a pointed affine scheme

A biorthogonal family gives the lower bound. Equality means that its
directions detect every nonzero differential. Conversely, a generating
set bounds the dimension from above.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

open _root_.PhaseTwo.OrbitFieldGradedLocal

variable {ι : Type} [Fintype ι]

omit [CharP K 2] [IsAlgClosed K] in
theorem independent [DecidableEq ι] {V : Type} [AddCommGroup V] [Module K V] (u : ι → V)
    (h : ∀ i, ∃ f : V →ₗ[K] K, ∀ j, f (u j) = if i = j then 1 else 0) :
    LinearIndependent K u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨f,hf⟩ := h i
  have he := congrArg f hc
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul,map_zero] at he
  · rwa [hf,ite_eq_left rfl,smul_eq_mul,mul_one] at he
  intro j _ hj
  rw [map_smul,hf,ite_eq_right hj.symm,smul_zero]

omit [CharP K 2] [IsAlgClosed K] in
theorem lower_aux [DecidableEq ι] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (u : ι → V)
    (h : ∀ i, ∃ f : V →ₗ[K] K, ∀ j, f (u j) = if i = j then 1 else 0) :
    Fintype.card ι ≤ finrank K V ∧
      (finrank K V = Fintype.card ι →
        ∀ f : V →ₗ[K] K, (∀ i, f (u i) = 0) → ∀ v, f v = 0) := by
  have hi := independent u h
  refine ⟨hi.fintype_card_le_finrank,fun hd f hf v => ?_⟩
  have ht : Submodule.span K (Set.range u) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf i
  rw [hi.span_eq_top_of_card_eq_finrank' hd.symm] at ht
  exact ht (show v ∈ (⊤ : Submodule K V) from trivial)

omit [CharP K 2] [IsAlgClosed K] in
theorem lower [DecidableEq ι] [Algebra.FiniteType K R] (u : ι → tangentSpace x)
    (h : ∀ i, ∃ f : R, ∀ j, (u j).val f = if i = j then 1 else 0) :
    Fintype.card ι ≤ finrank K (tangentSpace x) ∧
      (finrank K (tangentSpace x) = Fintype.card ι →
        ∀ f : R, (∀ i, (u i).val f = 0) → ∀ v : tangentSpace x, v.val f = 0) := by
  let := finite_tangent x
  have hi := lower_aux (K := K) u (fun i => ⟨test x (h i).choose,(h i).choose_spec⟩)
  exact ⟨hi.1,fun hd f hf v => hi.2 hd (test x f) hf v⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem upper (x : R →ₐ[K] K) (f : ι → R)
    (h : ∀ a : R, a ∈ Algebra.adjoin K (Set.range f)) :
    finrank K (tangentSpace x) ≤ Fintype.card ι := by
  let g : tangentSpace x →ₗ[K] (ι → K) := LinearMap.pi fun i => test x (f i)
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change v.val a = 0
    induction h a using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i,rfl⟩ := hb
      exact congrFun hv i
    | algebraMap c => exact tangent_scalar v c
    | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
    | mul _ _ _ _ h₁ h₂ => rw [v.property,h₁,h₂,mul_zero,mul_zero,zero_add]
  rw [← finrank_pi K]
  exact LinearMap.finrank_le_finrank_of_injective hi

def lineFirst (x : Null G) : tangentSpace (atZero G) :=
  ⟨coeffAt x 1,fun a b => (coeff_multiply x a b).1⟩

def extFirst (red : G.Reductive) (x : Null G) :
    tangentSpace (extMark red ⟨0,G.local_rsq_zero⟩) :=
  ⟨(coeffAt x 1).comp (evalExt red).toLinearMap,fun a b => by
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
    exact (coeff_multiply x _ _).1⟩

def extSecond (red : G.Reductive) (x : Null G)
    (hx : ∀ f, coeffAt x 1 (evalExt red f) = 0) :
    tangentSpace (extMark red ⟨0,G.local_rsq_zero⟩) :=
  ⟨(coeffAt x 2).comp (evalExt red).toLinearMap,fun a b => by
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,(coeff_multiply x _ _).2,
      hx,zero_mul,add_zero]
    rfl⟩

end PhaseTwo.ManuscriptOrbit.Smooth
