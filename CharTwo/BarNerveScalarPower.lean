import CharTwo.BarNerveScalarPoints

/-!
# Scalar extension in each degree of the cochain complex
The coordinate algebra of the ordered power over the larger field
is computed by base change, including the zero-fold power. The
result respects both the projection and the inclusion of that degree.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_dist finiteAug

open Bar.Nerve.Regular
set_option maxHeartbeats 450000

/-- Evaluate on the restricted universal tuple and extend the map linearly. -/
def nervePowerMap (n : ℕ) : L ⊗[K] Power K G.First n →ₐ[L] Power L (G.extendField L).First n :=
  let P := Power L (G.extendField L).First n
  let : Algebra K P := Algebra.compHom P (algebraMap K L)
  let : IsScalarTower K L P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a := AlgHom.id L P
  Scalar.extend L (atTuple
    ((tuple (G.extendField L).firstGroup n a).map (G.firstRestrictPoint L P))
    ((List.length_map _).trans (tuple_length n a)))

theorem nervePowerMap_coeff (n : ℕ) (f : G.FirstCochains) :
    G.nervePowerMap L n ((1 : L) ⊗ₜ[K] f.coeff n) = (G.scalarNerve L f).coeff n := by
  let P := Power L (G.extendField L).First n
  let : Algebra K P := Algebra.compHom P (algebraMap K L)
  let : IsScalarTower K L P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a := AlgHom.id L P
  rw [← eval_generic (G.scalarNerve L f) n, G.scalarNerve_eval L P,
    eval_tuple f _ ((List.length_map _).trans (tuple_length n a))]
  exact Scalar.extend_one L _ _

theorem nervePowerMap_project (n : ℕ) (x : L ⊗[K] G.FirstCochains) :
    G.nervePowerMap L n ((project G.firstGroup n).baseChange L x) =
      project (G.extendField L).firstGroup n (G.extendNerve L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f =>
    rw [LinearMap.baseChange_tmul, Scalar.map_tmul, project_eq, nervePowerMap_coeff,
      extendNerve_tmul, map_smul, project_eq]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem nervePowerMap_incl (n : ℕ) (x : L ⊗[K] Power K G.First n) :
    G.extendNerve L ((incl G.firstGroup n).baseChange L x) =
      incl (G.extendField L).firstGroup n (G.nervePowerMap L n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    rw [LinearMap.baseChange_tmul, extendNerve_tmul, Scalar.map_tmul, map_smul]
    apply congrArg (c • ·)
    apply Bar.Nerve.Regular.ext
    funext m
    by_cases h : m = n
    · subst m
      rw [incl_same, ← nervePowerMap_coeff, incl_same]
    · have hz : (incl G.firstGroup n a).Homogeneous n := fun _ hm => incl_other _ hm
      rw [incl_other _ h, G.scalarNerve_degree L hz _ h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem nervePowerMap_bijective (n : ℕ) : Function.Bijective (G.nervePowerMap L n) := by
  constructor
  · have retract (x : L ⊗[K] Power K G.First n) :
        (project G.firstGroup n).baseChange L ((incl G.firstGroup n).baseChange L x) = x := by
      induction x using TensorProduct.inductionOn with
      | tmul c a => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, project_eq, incl_same]
      | add x y hx hy => simp only [map_add, hx, hy]
    intro x y h
    have he := (G.extendNerve L).injective
      ((G.nervePowerMap_incl L n x).trans ((congrArg (incl _ n) h).trans
        (G.nervePowerMap_incl L n y).symm))
    exact (retract x).symm.trans
      ((congrArg ((project G.firstGroup n).baseChange L) he).trans (retract y))
  · intro a
    obtain ⟨x,hx⟩ := (G.extendNerve L).surjective (incl (G.extendField L).firstGroup n a)
    exact ⟨_, (G.nervePowerMap_project L n x).trans (by rw [hx, project_eq, incl_same])⟩

def extendNervePower (n : ℕ) :
    L ⊗[K] Power K G.First n ≃ₐ[L] Power L (G.extendField L).First n :=
  AlgEquiv.ofBijective _ (G.nervePowerMap_bijective L n)

theorem extendNervePower_project (n : ℕ) (x : L ⊗[K] G.FirstCochains) :
    G.extendNervePower L n ((project G.firstGroup n).baseChange L x) =
      (G.extendNerve L x).coeff n :=
  (G.nervePowerMap_project L n x).trans (project_eq _ _)

theorem extendNervePower_incl (n : ℕ) (x : L ⊗[K] Power K G.First n) :
    G.extendNerve L ((incl G.firstGroup n).baseChange L x) =
      incl (G.extendField L).firstGroup n (G.extendNervePower L n x) :=
  G.nervePowerMap_incl L n x

theorem extendNervePower_eval {R : Type} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (l : List ((G.extendField L).firstGroup.Point R)) {n : ℕ}
    (h : l.length = n) (a : Power K G.First n) (c : L) :
    atTuple l h (G.extendNervePower L n (c ⊗ₜ[K] a)) =
      algebraMap L R c * atTuple (l.map (G.firstRestrictPoint L R)) ((List.length_map _).trans h) a := by
  have e := G.extendNerve_eval L R l c (incl G.firstGroup n a)
  rw [eval_tuple _ _ h, eval_tuple _ _ ((List.length_map _).trans h), incl_same,
    ← extendNervePower_project, LinearMap.baseChange_tmul, project_eq, incl_same] at e
  exact e


end
end CharTwo.AffineGroup
