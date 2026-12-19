import CharTwo.VertexTrace
import CharTwo.VertexSlices
import CharTwo.VertexCoind

/-!
# A graded self-duality argument

Assume the multiset of basis shifts is symmetric about half of its top
degree. Reverse the coordinates of the multiplication pairing using
that symmetry. This gives a graded endomorphism of the ring, injective
for a domain, hence bijective by finite-dimensional degree comparison.
-/

noncomputable section
namespace CharTwo.Vertex.Free

open Regular Transfer
set_option autoImplicit false

variable {σ K R B : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ] [Fintype B]
  {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

/-- The shifts admit an order reversing their degrees about a top shift. -/
def Symmetric (w : B → ℕ) : Prop := ∃ (b : B) (τ : B ≃ B), ∀ j, w j + w (τ j) = w b

namespace Presentation

variable (P : Presentation K H d w r g)

def pairing (P : Presentation K H d w r g) (b : B) (τ : B ≃ B) : R →ₗ[K] R where
  toFun x := combine (algebraMap K R) r g (fun j => P.coord b (x * g (τ j)))
  map_add' x y := by
    apply P.coord_ext
    intro j
    rw [map_add,P.coord_combine,P.coord_combine,P.coord_combine,add_mul,map_add]
  map_smul' c x := by
    apply P.coord_ext
    intro j
    change P.coord j _ = P.coord j (c • _)
    rw [map_smul,P.coord_combine,P.coord_combine,smul_mul_assoc,map_smul]

theorem pairing_apply (b : B) (τ : B ≃ B) (x : R) (j : B) :
    P.coord j (P.pairing b τ x) = P.coord b (x*g (τ j)) :=
  P.coord_combine _ _

theorem pairing_injective [IsDomain R] (b : B) (τ : B ≃ B) :
    Function.Injective (P.pairing b τ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply P.pairing_zero b
  intro j
  obtain ⟨j,rfl⟩ := τ.surjective j
  rw [← P.pairing_apply,hx,map_zero]

theorem pairing_grade (G : Grading (algebraMap K R) H)
    {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b)
    {x : R} {q : ℤ} (hx : H q x) : H q (P.pairing b τ x) := by
  apply (G.fixed_iff _ _).mp
  apply P.basis.repr.injective
  ext ⟨j,a⟩
  rw [P.project_repr]
  split
  · rfl
  next hn =>
    symm
    rw [← P.coord_coeff,P.pairing_apply]
    by_contra he
    have hh := P.coord_grade G (G.multiply hx (P.generator (τ j))) b a he
    have hw := ht j
    simp only [weight,Nat.cast_add,Nat.cast_mul] at hn
    omega

variable [IsDomain R]

theorem pairing_surjective (G : Grading (algebraMap K R) H)
    {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b) :
    Function.Surjective (P.pairing b τ) := by
  let L := P.pairing b τ
  let f := weight (σ := σ) d w
  let v := word r g
  let u := L ∘ v
  have hv (i) : H (f i) (v i) := P.term G i
  have hu (i) : H (f i) (u i) := P.pairing_grade G ht (hv i)
  have hi : LinearIndependent K u :=
    P.independent.map' L (LinearMap.ker_eq_bot.mpr (P.pairing_injective _ _))
  have hs : Submodule.span K (Set.range u) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨v i,rfl⟩
  intro y
  change y ∈ LinearMap.range L
  obtain ⟨S,hS⟩ := G.decompose y
  rw [← hS]
  apply Submodule.sum_mem
  intro q _
  let N := q.toNat
  let : Finite (Slice f N) := finite_slice P.pos w N
  have he : space K f N u = space K f N v :=
    space_eq G hu hv P.spanning P.independent (hi.comp _ Subtype.val_injective)
  apply hs
  apply space_subset K f N u
  rw [he]
  exact pure_mem_space G hv P.spanning (G.homogeneous q y) (by unfold N;omega)

open MvPolynomial Injective

variable [Algebra (Poly σ K) R] (hm : ∀ f : Poly σ K, algebraMap (Poly σ K) R f = aeval r f)

/-- The algebraic dual over the polynomial parameters is isomorphic to
the ring itself as an R-module. -/
theorem adjoint_of_surjective {b : B} {τ : B ≃ B}
    (hs : Function.Surjective (P.pairing b τ)) :
    Function.Bijective (Coind.adjoint (A := R) (P.linearCoord hm b)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply P.pairing_zero b
    intro j
    have he := congrArg (fun F : Coind (Poly σ K) R (Poly σ K) => F (g j)) hx
    rw [mul_comm x]
    exact he
  intro F
  let f (j : B) := F (g (τ j))
  obtain ⟨x,hx⟩ := hs (combine (algebraMap K R) r g f)
  refine ⟨x,?_⟩
  change (Coind.adjoint (A := R) (P.linearCoord hm b) x).lin = F.lin
  apply (P.moduleBasis hm).ext
  intro j
  obtain ⟨k,rfl⟩ := τ.surjective j
  rw [P.moduleBasis_apply]
  change P.coord b (g (τ k) * x) = F (g (τ k))
  rw [mul_comm,← P.pairing_apply,hx,P.coord_combine]

theorem adjoint_bijective (G : Grading (algebraMap K R) H)
    {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b) :
    Function.Bijective (Coind.adjoint (A := R) (P.linearCoord hm b)) :=
  P.adjoint_of_surjective hm (P.pairing_surjective G ht)

end Presentation
end CharTwo.Vertex.Free
