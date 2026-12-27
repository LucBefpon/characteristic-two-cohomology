import CharTwo.VertexCartanComparison

/-!
# Characters of the internally graded Cartan algebra

Each simultaneous eigenspace and degree is the direct sum of the
corresponding weight spaces inside the actual induced modules.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open Vertex
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) [Infinite K]

abbrev eigSection (μ : F.P) (i : d.Λ) :=
  d.weights.eig (inducedAct d.weights i.val) μ

def cartanWeight (μ : F.P) : Submodule K d.Cartan where
  carrier := {x | ∀ i : d.Λ, d.cartanFamily.component i x ∈ d.eigSection μ i}
  zero_mem' i := by rw [map_zero];exact Submodule.zero_mem _
  add_mem' hx hy i := by rw [map_add];exact Submodule.add_mem _ (hx i) (hy i)
  smul_mem' c _ hx i := by rw [map_smul];exact Submodule.smul_mem _ c (hx i)

abbrev joint (q : ℤ) (μ : F.P) := d.cartanPiece d.degree q ⊓ d.cartanWeight μ

theorem mem_cartanWeight {μ : F.P} {z : d.Cartan} :
    z ∈ d.cartanWeight μ ↔ ∀ (i : d.Λ) (g : G.Point K), g ∈ d.weights.torus →
      ∀ y : G.Point K, z.val.coeff i (g⁻¹*y) = d.weights.χ μ g * z.val.coeff i y := by
  constructor
  · intro h i g hg y
    exact congrFun (congrArg Subtype.val (h i g hg)) y
  intro h i g hg
  exact Subtype.ext (funext (h i g hg))

theorem incl_degree (i : d.Λ) (f : d.nabla i.val) :
    d.cartanFamily.incl i f ∈ d.cartanPiece d.degree (d.degree i.val) := by
  intro j hj
  erw [IndexedAlgebra.incl_val,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ rfl))]

theorem incl_joint {q : ℤ} {μ : F.P} {i : d.Λ} (h : d.degree i.val = q)
    (f : d.eigSection μ i) : d.cartanFamily.incl i f.val ∈ d.joint q μ := by
  refine ⟨h ▸ d.incl_degree _ _,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    erw [IndexedAlgebra.component_incl]
    exact f.property
  erw [IndexedAlgebra.component_other _ hj]
  exact Submodule.zero_mem _

namespace Expansion

variable {d} (h : d.Expansion) (q : ℤ) (μ : F.P)

abbrev family (h : d.Expansion) (q : ℤ) (μ : F.P) :=
  ∀ i : ↥(h.degrees q), d.eigSection μ i.val

def extract (h : d.Expansion) (q : ℤ) (μ : F.P) :
    d.joint q μ →ₗ[K] h.family q μ :=
  LinearMap.pi fun i =>
    ((d.cartanFamily.component i.val).comp (d.joint q μ).subtype).codRestrict _
      fun x => x.property.2 i.val

theorem extract_apply (x : d.joint q μ) (i : ↥(h.degrees q)) :
    (h.extract q μ x i).val = d.cartanFamily.component i.val x.val := rfl

theorem extract_injective : Function.Injective (h.extract q μ) := by
  intro x y he
  apply Subtype.ext
  apply Indexed.ext
  intro i
  by_cases hi : d.degree i.val = q
  · let j : ↥(h.degrees q) := ⟨i,h.mem_degrees.mpr hi⟩
    exact congrArg (fun z : d.eigSection μ i => z.val.val) (congrFun he j)
  exact (x.property.1 i hi).trans (y.property.1 i hi).symm

theorem extract_surjective : Function.Surjective (h.extract q μ) := by
  intro f
  let g (i : ↥(h.degrees q)) := d.cartanFamily.incl i.val (f i).val
  have hm (i : ↥(h.degrees q)) : g i ∈ d.joint q μ :=
    d.incl_joint (h.mem_degrees.mp i.property) (f i)
  refine ⟨⟨∑ i, g i,Submodule.sum_mem _ (fun i _ => hm i)⟩,?_⟩
  funext j
  apply Subtype.ext
  change d.cartanFamily.component j.val (∑ i, g i) = (f j).val
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact IndexedAlgebra.component_incl _ _ _
  intro i _ hi
  exact IndexedAlgebra.component_other _ (fun he => hi (Subtype.ext he.symm)) _

def jointEquiv (h : d.Expansion) (q : ℤ) (μ : F.P) :
    d.joint q μ ≃ₗ[K] h.family q μ :=
  LinearEquiv.ofBijective (h.extract q μ) ⟨h.extract_injective _ _,h.extract_surjective _ _⟩

theorem joint_rank (hf : ∀ i : d.Λ, Module.Finite K (d.nabla i.val)) :
    Module.finrank K (d.joint q μ) = ∑ i ∈ h.degrees q, d.sectionMultiplicity i.val μ := by
  let hf' (i : ↥(h.degrees q)) : Module.Finite K (d.eigSection μ i.val) := by
    let := hf i.val
    exact inferInstance
  rw [(h.jointEquiv q μ).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_attach _ (fun i : d.Λ => d.sectionMultiplicity i.val μ)

end Expansion
end CharTwo.AffineGroup.Flag.Data
