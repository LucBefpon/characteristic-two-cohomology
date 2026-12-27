import PhaseTwo.ManuscriptLateSpProductIso
import PhaseTwo.ManuscriptLateSpEmpty

/-! # Theorem 12.6, the product of symplectic groups

The finite list gives the ranks of the factors. The empty list uses
the terminal group of matrices on the zero-dimensional space. The
representation is an affine group isomorphism, with both directions
defined on the coordinate rings.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC PhaseTwo.Rep PhaseTwo.DerivedCover
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {L : AffineGroup K B} {F : G.Flag} {d : F.Data}

structure Scheme (K : Type) [Field K] where
  coord : Type
  [comm : CommRing coord]
  [alg : Algebra K coord]
  [fg : Algebra.FiniteType K coord]
  group : AffineGroup K coord

attribute [instance] Scheme.comm Scheme.alg Scheme.fg
attribute [local instance] finite tensor_finiteType

def product (K : Type) [Field K] : List ℕ → Scheme K
  | [] => ⟨Coord K 0,group K 0⟩
  | n::l => ⟨Coord K n ⊗[K] (product K l).coord,prodGroup (group K n) (product K l).group⟩

def IsProduct (G : AffineGroup K A) : Prop :=
  ∃ l : List ℕ, (∀ n ∈ l, 0 < n) ∧ Nonempty (G.Isomorphism (product K l).group)

theorem IsProduct.cons {C : Type} [CommRing C] [Algebra K C] {P : AffineGroup K C}
    {n : ℕ} (hn : 0 < n) (e : L.Isomorphism (group K n)) (h : IsProduct P)
    (u : (prodGroup L P).Isomorphism G) : IsProduct G := by
  obtain ⟨l,hl,⟨j⟩⟩ := h
  refine ⟨n::l,?_,⟨u.reverse.thenIso (prodIso e j)⟩⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · exact hn
  exact hl _ h

variable [CharP K 2] [IsAlgClosed K]

theorem reduced (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (l : List ℕ) :
    IsReduced ((product K l).group.Q ⧸ (product K l).group.polyD.equations) ∧
    IsReduced ((product K l).coord ⧸ Inversion.equations (product K l).group.σ) := by
  induction l with
  | nil => exact ⟨lie_reduced K 0,group_reduced K 0⟩
  | cons n l ih =>
    exact ⟨(Product.lie_reduced_iff (group K n) (product K l).group).mpr
      ⟨lie_reduced K n,ih.1⟩,(Product.group_reduced_iff (group K n) (product K l).group).mpr
      ⟨group_reduced K n,ih.2⟩⟩

theorem IsProduct.sufficient [Algebra.FiniteType K A] (h : IsProduct G) (red : G.Reductive) :
    IsReduced (G.Q ⧸ G.polyD.equations) ∧ IsReduced (A ⧸ Inversion.equations G.σ) := by
  obtain ⟨l,_,⟨e⟩⟩ := h
  have he := etale_of_iso e
  exact ⟨(EtalePower.lie_reduced_iff (π := e.hom) he).mp (reduced K l).1,
    (EtalePower.group_reduced_iff red (isogeny_of_iso e) he).mp (reduced K l).2⟩
end
end PhaseTwo.ManuscriptLate.Sp
