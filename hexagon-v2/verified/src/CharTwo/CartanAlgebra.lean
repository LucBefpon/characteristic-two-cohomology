import CharTwo.Height
import CharTwo.Increasing
import CharTwo.SymbolRegular

/-!
# Sections, the Cartan algebra and the height-graded multiplication

All the homogeneous summands are realized as regular functions on G
with the right transformation laws of the opposite Borel. In particular
the multiplication in the comparison target is pointwise multiplication
of those sections together with addition of their weight labels.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

namespace AlgebraAction
variable (X : G.AlgebraAction B)

def upperFixed (F : G.Flag) : Subalgebra K B where
  carrier := {x | ∀ g ∈ F.U, X.act g x = x}
  zero_mem' _ _ := map_zero _
  one_mem' _ _ := map_one _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  algebraMap_mem' c g _ := (X.act g).commutes c

theorem mem_upperFixed {x : B} :
    x ∈ X.upperFixed F ↔ ∀ g ∈ F.U, X.act g x = x := Iff.rfl

end AlgebraAction

namespace Flag.Data
variable [Infinite K]

/-- Costandard modules, by regular induction from B⁻. -/
abbrev nabla (a : F.P) := G.Induced d.weights a

theorem nabla_mul {i j : F.P} {f h : G.Point K → K} (hf : f ∈ d.nabla i)
    (hh : h ∈ d.nabla j) : f*h ∈ d.nabla (i+j) := by
  refine ⟨?_, fun g u hu => ?_, fun g t ht => ?_⟩
  · obtain ⟨a, ha⟩ := hf.1
    obtain ⟨b, hb⟩ := hh.1
    exact ⟨a*b, (map_mul G.regular a b).trans (congrArg₂ (·*·) ha hb)⟩
  · rw [Pi.mul_apply, hf.2.1 _ _ hu, hh.2.1 _ _ hu, Pi.mul_apply]
  · have he : d.weights.χ (i+j) t = d.weights.χ i t * d.weights.χ j t := by
      obtain ⟨z,rfl⟩ := ht
      change F.T.χ _ _ = F.T.χ _ _ * F.T.χ _ _
      rw [Torus.χ_apply, Torus.χ_apply, Torus.χ_apply, character_add, Units.val_mul]
    rw [Pi.mul_apply, hf.2.2 _ _ ht, hh.2.2 _ _ ht, Pi.mul_apply, he, mul_mul_mul_comm]

theorem nabla_one : (1 : G.Point K → K) ∈ d.nabla 0 := by
  refine ⟨⟨1, map_one G.regular⟩, fun _ _ _ => rfl, fun g t ht => ?_⟩
  obtain ⟨z,rfl⟩ := ht
  change (1 : K) = F.T.χ 0 _ * 1
  rw [Torus.χ_apply, character_zero, Units.val_one, one_mul]

def cartanFamily : IndexedAlgebra K (G.Point K → K) d.Λ where
  space i := d.nabla i.val
  one := d.nabla_one
  mul := d.nabla_mul

/-- The actual direct sum over the self-dual dominant weights. -/
abbrev Cartan := ↥d.cartanFamily.sums

def cartanPiece (f : F.P → ℤ) (q : ℤ) : Submodule K d.Cartan where
  carrier := {a | ∀ i : d.Λ, f i.val ≠ q → a.val.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by
    change (x.val+y.val).coeff i = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx _ hi, hy _ hi, add_zero]
  smul_mem' c x hx i hi := by
    change (c • x.val).coeff i = 0
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx _ hi, smul_zero]

variable (X : G.AlgebraAction B)

/-- The height filtration on a rational algebra. -/
def heightFiltration : Increasing K B where
  space := d.W X.rep
  one := d.W_one X
  mul := d.W_mul X
  mono := d.W_mono X.rep
  exhaustive := d.W_exhaustive X.rep

abbrev GrW := (d.heightFiltration X).Gr

def leading (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) : d.GrW X :=
  (d.heightFiltration X).term m ⟨x,hx⟩

theorem leading_mul {m n : ℤ} {x y : B} (hx : x ∈ d.W X.rep m) (hy : y ∈ d.W X.rep n) :
    d.leading X m x hx * d.leading X n y hy =
      d.leading X (m+n) (x*y) (d.W_mul X hx hy) :=
  (d.heightFiltration X).term_mul ⟨x,hx⟩ ⟨y,hy⟩

theorem leading_zero_iff {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) :
    d.leading X m x hx = 0 ↔ x ∈ d.W X.rep (m-1) :=
  (d.heightFiltration X).term_zero_iff ⟨x,hx⟩

/-- The image in the height-graded ring of the induced filtration on a
subspace. The condition is imposed on every height separately. -/
def inducedPiece (P : Submodule K B) (z : d.GrW X) : Prop :=
  ∀ m, ∃ (x : B) (hx : x ∈ d.W X.rep m), x ∈ P ∧
    d.leading X m x hx = (d.heightFiltration X).component m z

/-- Weight-graded isomorphism on U-invariants. -/
structure UpperIso where
  equiv : X.upperFixed F ≃ₐ[K] AddMonoidAlgebra K d.Λ
  weight : ∀ (a : F.P) (x : X.upperFixed F),
    x.val ∈ d.weight X.rep a ↔ ∀ i : d.Λ, i.val ≠ a → (equiv x).coeff i = 0

/-- The height-graded G-algebra isomorphism. Equivariance on the
generating terms is written as a formula for every coefficient and
every point, so uses left translation on the induced modules. -/
structure HeightIso where
  equiv : d.GrW X ≃ₐ[K] d.Cartan
  height : ∀ m z, equiv z ∈ d.cartanPiece d.height m ↔ z ∈ (d.heightFiltration X).grade m
  action : ∀ (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) (g : G.Point K) (i : d.Λ) (y : G.Point K),
    (equiv (d.leading X m (X.act g x) (d.W_act X hx g))).val.coeff i y =
      (equiv (d.leading X m x hx)).val.coeff i (g⁻¹*y)

end Flag.Data
end
end CharTwo.AffineGroup
