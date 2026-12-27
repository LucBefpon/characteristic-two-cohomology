import CharTwo.VertexFChamber
import CharTwo.VertexIndexedGrading

/-!
# Polynomial restrictions of sections

A chart in this file records injective restriction on each section
space. The same polynomial may occur in different weights. The
operators below therefore work on the actual indexed algebra and keep
the weight as part of the data.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false

variable {ι K B σ : Type} [AddCommMonoid ι] [Field K] [CommRing B] [Algebra K B]
    {E : IndexedAlgebra K B ι} {δ : ι}

structure Cell (E : IndexedAlgebra K B ι) (σ : Type) where
  res : ∀ i, E.space i →ₗ[K] Poly σ K
  injective : ∀ i, Function.Injective (res i)
  one : res 0 ⟨1,E.one⟩ = 1
  product : ∀ i j (x : E.space i) (y : E.space j),
    res (i+j) ⟨x.val*y.val,E.mul x.property y.property⟩ = res i x * res j y

namespace Cell
variable (U : Cell E σ) {i j : ι} {x y : E.sums} {p q : Poly σ K}

def read (i : ι) : E.sums →ₗ[K] Poly σ K := (U.res i).comp (E.component i)

theorem read_incl (i : ι) (x : E.space i) : U.read i (E.incl i x) = U.res i x := by
  rw [read,LinearMap.comp_apply,E.component_incl]

theorem read_other (h : i ≠ j) (x : E.space j) : U.read i (E.incl j x) = 0 := by
  rw [read,LinearMap.comp_apply,E.component_other h,map_zero]

theorem read_zero (i : ι) (x : E.sums) : U.read i x = 0 ↔ x.val.coeff i = 0 := by
  constructor
  · intro h
    exact congrArg Subtype.val (U.injective i (h.trans (map_zero _).symm))
  intro h
  rw [read,LinearMap.comp_apply,show E.component i x = 0 from Subtype.ext h,map_zero]

theorem ext (h : ∀ i, U.read i x = U.read i y) : x = y :=
  Indexed.ext E fun i => congrArg Subtype.val (U.injective i (h i))

def Pure (i : ι) (x : E.sums) (p : Poly σ K) : Prop :=
  ∃ u : E.space i, x = E.incl i u ∧ U.res i u = p

theorem incl (i : ι) (u : E.space i) : U.Pure i (E.incl i u) (U.res i u) := ⟨u,rfl,rfl⟩

theorem unit : U.Pure 0 1 1 := ⟨_,E.incl_unit.symm,U.one⟩

theorem zero (i : ι) : U.Pure i 0 0 := ⟨0,(map_zero _).symm,map_zero _⟩

variable {U}

theorem Pure.here (h : U.Pure i x p) : U.read i x = p := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact U.read_incl i u

theorem Pure.other (h : U.Pure i x p) (hji : j ≠ i) : U.read j x = 0 := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact U.read_other hji u

theorem Pure.unique (hx : U.Pure i x p) (hy : U.Pure i y p) : x = y := by
  apply U.ext
  intro j
  by_cases hj : j = i
  · rw [hj,hx.here,hy.here]
  rw [hx.other hj,hy.other hj]

theorem Pure.mul (hx : U.Pure i x p) (hy : U.Pure j y q) : U.Pure (i+j) (x*y) (p*q) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨_,E.incl_mul a b,U.product _ _ _ _⟩

theorem Pure.pow (hx : U.Pure i x p) (n : ℕ) : U.Pure (n • i) (x^n) (p^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero,pow_zero];exact U.unit
  | succ n ih => rw [succ_nsmul,pow_succ,pow_succ];exact ih.mul hx

theorem Pure.one_pow (hx : U.Pure i x 1) (n : ℕ) : U.Pure (n • i) (x^n) 1 := by
  simpa only [_root_.one_pow] using hx.pow n

variable [Fintype σ] [CharP K 2] [IsAlgClosed K]

/-- In a weight δ+2i, the Cartier image is the restriction of a section
of weight i. If the half-weight would be outside the monoid, the image
vanishes whenever that half-weight is a difference of two weights. -/
structure Stable (U : Cell E σ) (δ : ι) : Prop where
  chamber : Chamber δ
  lift : ∀ i (u : E.space (key δ i)), ∃ v : E.space i,
    U.res i v = cartier K σ (U.res (key δ i) u)
  missing : ∀ i j k, (i+i)+j = key δ k → (¬ ∃ l, j = key δ l) →
    ∀ u : E.space j, cartier K σ (U.res j u) = 0

namespace Stable
variable (h : U.Stable δ)

include h in
theorem exists_image (x : E.sums) :
    ∃ y : E.sums, ∀ i, U.read i y = cartier K σ (U.read (key δ i) x) := by
  induction x using E.induction with
  | zero => exact ⟨0,fun i => by rw [map_zero,map_zero,map_zero]⟩
  | add x y hx hy =>
    obtain ⟨x',hx'⟩ := hx
    obtain ⟨y',hy'⟩ := hy
    exact ⟨x'+y',fun i => by rw [map_add,hx',hy',map_add,map_add]⟩
  | hom j u =>
    by_cases hj : ∃ k, j = key δ k
    · obtain ⟨k,rfl⟩ := hj
      obtain ⟨v,hv⟩ := h.lift k u
      refine ⟨E.incl k v,fun i => ?_⟩
      by_cases hi : i = k
      · rw [hi,U.read_incl,U.read_incl,hv]
      rw [U.read_other hi,U.read_other (fun he => hi (h.chamber.injective he)),map_zero]
    exact ⟨0,fun i => by rw [map_zero,U.read_other (fun he => hj ⟨i,he.symm⟩),map_zero]⟩

def op (h : U.Stable δ) : E.sums →+ E.sums :=
  AddMonoidHom.mk' (fun x => (h.exists_image x).choose) (by
    intro x y
    apply U.ext
    intro i
    rw [(h.exists_image (x+y)).choose_spec,map_add,map_add,map_add,
      (h.exists_image x).choose_spec,(h.exists_image y).choose_spec])

theorem read_op (x : E.sums) (i : ι) :
    U.read i (h.op x) = cartier K σ (U.read (key δ i) x) :=
  (h.exists_image x).choose_spec i

theorem read_iterate (n : ℕ) (x : E.sums) (i : ι) :
    U.read i (iterate h.op n x) = iterate (cartier K σ) n (U.read ((key δ)^[n] i) x) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [iterate_succ,iterate_succ,h.read_op,ih,Function.iterate_succ_apply]

theorem on_pure (hx : U.Pure (key δ i) x p) :
    U.Pure i (h.op x) (cartier K σ p) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,hv⟩ := h.lift i u
  refine ⟨v,U.ext fun j => ?_,hv⟩
  rw [h.read_op]
  by_cases hj : j = i
  · rw [hj,U.read_incl,U.read_incl,hv]
  rw [U.read_other (fun he => hj (h.chamber.injective he)),map_zero,U.read_other hj]

theorem off_pure (hx : U.Pure i x p) (hi : ¬ ∃ j, i = key δ j) : h.op x = 0 := by
  apply U.ext
  intro j
  rw [h.read_op,hx.other (fun he => hi ⟨j,he.symm⟩),map_zero,map_zero]

end Stable
end Cell
end CharTwo.Vertex.FRegular
