import PhaseTwo.ManuscriptLatePfComplete

/-! # Proposition 12.1, invariance under the first Frobenius kernel

Test congruence by symplectic matrices having entrywise square
equal to the identity, over every test algebra.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Z : Mat n R} {I H : Col n}

def First (g : Sp.Mat n R) : Prop := ∀ i j, g.val i j ^ 2 = (1 : Mat n R) i j

def Fixed (K : Type) [Field K] [Algebra K R] (Z : Mat n R) : Subalgebra K R where
  carrier := {z | ∀ (S : Type) [CommRing S] [Algebra K S] (x y : R →ₐ[K] S) (g : Sp.Mat n S),
    First g → Z.map y = g.val * Z.map x * g.val.transpose → y z = x z}
  algebraMap_mem' c _ _ _ x y _ _ _ := (y.commutes c).trans (x.commutes c).symm
  zero_mem' _ _ _ x y _ _ _ := (map_zero y).trans (map_zero x).symm
  one_mem' _ _ _ x y _ _ _ := (map_one y).trans (map_one x).symm
  add_mem' {a b} ha hb S _ _ x y g h he := by
    rw [map_add,map_add,ha S x y g h he,hb S x y g h he]
  mul_mem' {a b} ha hb S _ _ x y g h he := by
    rw [map_mul,map_mul,ha S x y g h he,hb S x y g h he]

theorem first_diag [CharP R 2] {g : Sp.Mat n R} (hg : First g) (hs : Z.transpose = Z) :
    (g.val * Z * g.val.transpose).diag = Z.diag := by
  have he : g.val.map (frobenius R 2) = 1 := Matrix.ext hg
  rw [diag_product hs,he,Matrix.one_mulVec]

theorem first_point [CharP R 2] {g : Sp.Mat n R} (hg : First g) (hs : Z.transpose = Z) :
    pointP (g.val * Z * g.val.transpose) = pointP Z := by
  have he : g.val.map (frobenius R 2) = 1 := Matrix.ext hg
  rw [point_decompose,first_diag hg hs,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,he,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,point_decompose]

variable [Algebra K R] [CharP K 2]

theorem fixed_point (Z : Mat n R) (hs : Z.transpose = Z) (alt : Bool) :
    (evaluation K (pointP Z) (pointV Z alt)).range ≤ Fixed K Z := by
  rintro _ ⟨x,rfl⟩ S _ _ p q g hg he
  rcases subsingleton_or_nontrivial S with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K S).injective 2
  have ht : (Z.map p).transpose = Z.map p := by rw [← Matrix.transpose_map,hs]
  have hv : pointV (g.val * Z.map p * g.val.transpose) alt = pointV (Z.map p) alt := by
    cases alt
    · exact first_diag hg ht
    rfl
  have hh : q.comp (evaluation K (pointP Z) (pointV Z alt)) =
      p.comp (evaluation K (pointP Z) (pointV Z alt)) := by
    rw [eval_comp,eval_comp,point_map,point_map,vector_point_map,vector_point_map,he,
      first_point hg ht,hv]
  exact DFunLike.congr_fun hh x

theorem principal_fixed (n r : ℕ) (alt : Bool) :
    (principalMap K n r alt).range ≤ Fixed K (ordinary K n r) :=
  fixed_point _ (ordinary_facts K n r).1 alt

end
end PhaseTwo.ManuscriptLate.Pf
