import CharTwo.CartanAlgebra
import CharTwo.CascadeLattice
import CharTwo.SmoothDomain
import CharTwo.VertexIndexedGrading

/-!
# The two nonnegative gradings on the actual Cartan algebra

The index set is the self-dual dominant monoid in the chosen character
lattice. The functions are regular functions on the given affine group.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open Vertex
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem lambda_uniqueSums : UniqueSums ↥d.Λ :=
  UniqueSums.of_injective_addHom d.Λ.subtype.toAddHom Subtype.val_injective inferInstance

section Infinite
variable [Infinite K]

abbrev degreePart (q : ℤ) (x : d.Cartan) := x ∈ d.cartanPiece d.degree q

abbrev heightPart (q : ℤ) (x : d.Cartan) := x ∈ d.cartanPiece d.height q

def cartanDegreeGrading : Regular.Grading (algebraMap K d.Cartan) d.degreePart :=
  Indexed.grading d.cartanFamily (fun i => d.degree i.val)
    (fun i j => d.degree_add i.val j.val) d.degree_nonneg

def cartanHeightGrading : Regular.Grading (algebraMap K d.Cartan) d.heightPart :=
  Indexed.grading d.cartanFamily (fun i => d.height i.val)
    (fun i j => d.height_add i.val j.val) d.height_nonneg

theorem cartan_domain_of_separating [IsDomain A] (h : G.separating) : IsDomain d.Cartan := by
  let := d.lambda_uniqueSums
  refine Indexed.domain d.cartanFamily ?_
  intro i j x y hx hy hx' hy'
  obtain ⟨a,ha⟩ := hx.1
  obtain ⟨b,hb⟩ := hy.1
  change G.regular a = x at ha
  change G.regular b = y at hb
  have hinj : Function.Injective G.regular := fun a b he => h (fun g => congrFun he g)
  rw [← ha,← hb,← map_mul]
  have ha' : a ≠ 0 := fun h => hx' (by rw [← ha,h,map_zero])
  have hb' : b ≠ 0 := fun h => hy' (by rw [← hb,h,map_zero])
  exact fun h => mul_ne_zero ha' hb' (hinj (h.trans (map_zero G.regular).symm))

end Infinite

theorem cartan_domain [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : G.Reductive) : IsDomain d.Cartan := by
  let := h.domain
  exact d.cartan_domain_of_separating (G.separating_of_smooth h.smooth)

variable [Infinite K]

/-- Nonnegative Cartan heights and the pointwise weight decomposition
force separation of the filtration on the original representation. -/
theorem HeightIso.bottom {d : F.Data} {X : G.AlgebraAction B} (e : d.HeightIso X) :
    (d.heightFiltration X).space (-1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have down (n : ℕ) : x ∈ d.W X.rep (-1-(n : ℤ)) := by
    induction n with
    | zero => rw [Nat.cast_zero,sub_zero];exact hx
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub]
      apply (d.leading_zero_iff X ih).mp
      apply e.equiv.injective
      rw [map_zero]
      apply d.cartanHeightGrading.positive (q := -1-(n : ℤ)) (by omega)
      exact (e.height _ _).mpr ⟨⟨x,ih⟩,rfl⟩
  apply (d.split X.rep).zero_of_proj
  intro i
  apply (d.split X.rep).bound (down (-d.height i).toNat) i
  change -1-↑(-d.height i).toNat < d.height i
  omega

end CharTwo.AffineGroup.Flag.Data
