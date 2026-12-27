import CharTwo.BarNerveScalarPower
import CharTwo.BarNerveScalarClasses
import CharTwo.BarNerveDiagonal
import CharTwo.BarScalarComparison

/-!
# Field change for the normalized comparison and the conjugation formulas
All assertions about the regular cochain complexes hold for any
finite type group. The final two assertions about polynomial coordinates
use the existing change of coordinates for a smooth group.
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

set_option maxHeartbeats 600000

theorem scalarNerve_hom (f : G.FirstCochains) :
    G.scalarNerve L (regularHom G.firstGroup f) =
      regularHom (G.extendField L).firstGroup (G.scalarNerve L f) := by
  apply Bar.Nerve.Regular.eval_ext
  intro R _ _ l
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [G.scalarNerve_eval L R, regularHom_eval, regularHom_eval]
  exact degeneracy_map (G.firstRestrictPoint L R) (LinearMap.id : R →ₗ[K] R) (map_one _)
    (fun s => (G.scalarNerve_eval L R s f).symm) l

theorem extendNerve_hom (x : L ⊗[K] G.FirstCochains) :
    G.extendNerve L ((regularHom G.firstGroup).baseChange L x) =
      regularHom (G.extendField L).firstGroup (G.extendNerve L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f => rw [LinearMap.baseChange_tmul, extendNerve_tmul, extendNerve_tmul,
      map_smul, scalarNerve_hom]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem scalarNerve_normalize (f : G.FirstCochains) :
    G.scalarNerve L (G.nerveNormalize f) =
      (G.extendField L).nerveNormalize (G.scalarNerve L f) := by
  rw [nerveNormalize, nerveNormalize, AlgHom.comp_apply, AlgHom.comp_apply, scalarNerve_realize,
    scalarNerve_distributions]

theorem extendNerve_normalize (x : L ⊗[K] G.FirstCochains) :
    G.extendNerve L (G.nerveNormalize.toLinearMap.baseChange L x) =
      (G.extendField L).nerveNormalize (G.extendNerve L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f => rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, extendNerve_tmul,
      extendNerve_tmul, map_smul, scalarNerve_normalize]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem extendNerve_normalized_iff (x : L ⊗[K] G.FirstCochains) :
    (G.extendNerve L x).Normalized ↔ G.nerveNormalize.toLinearMap.baseChange L x = x := by
  rw [← nerveNormalize_eq, ← extendNerve_normalize, (G.extendNerve L).injective.eq_iff]

def scalarNervePower (n : ℕ) : Power K G.First n →+* Power L (G.extendField L).First n :=
  (G.nervePowerMap L n).toRingHom.comp includeRight.toRingHom

theorem scalarNervePower_extends (n : ℕ) : Scalar.Extends K L (G.scalarNervePower L n) :=
  ⟨G.extendNervePower L n, fun _ => rfl⟩

theorem scalarNervePower_coeff (n : ℕ) (f : G.FirstCochains) :
    G.scalarNervePower L n (f.coeff n) = (G.scalarNerve L f).coeff n :=
  G.nervePowerMap_coeff L n f

section Points
variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

theorem scalarNervePower_tuple (n : ℕ) (p : Power L (G.extendField L).First n →ₐ[L] R) :
    tuple G.firstGroup n ((G.scalarNervePower_extends L n).point p) =
      (tuple (G.extendField L).firstGroup n p).map (G.firstRestrictPoint L R) := by
  have e : (G.scalarNervePower_extends L n).point p =
      atTuple ((tuple (G.extendField L).firstGroup n p).map (G.firstRestrictPoint L R))
        ((List.length_map _).trans (tuple_length n p)) := by
    ext a
    have h := G.extendNervePower_eval L (tuple (G.extendField L).firstGroup n p)
      (tuple_length n p) a 1
    rw [atTuple_tuple, map_one, one_mul] at h
    exact h
  rw [e]
  exact congrArg Subtype.val ((pointsEquiv G.firstGroup R n).apply_symm_apply
    ⟨(tuple (G.extendField L).firstGroup n p).map (G.firstRestrictPoint L R),
      (List.length_map _).trans (tuple_length n p)⟩)

theorem scalarNervePower_point (n : ℕ) (p : Power L (G.extendField L).First n →ₐ[L] R)
    (g : (G.extendField L).Point R) :
    (G.scalarNervePower_extends L n).point (((G.extendField L).nervePowerAction n).point p g) =
      (G.nervePowerAction n).point ((G.scalarNervePower_extends L n).point p)
        (G.restrictPoint L R g) := by
  apply G.nerveTuple_ext
  rw [scalarNervePower_tuple, nervePowerAction_point, nervePowerAction_point,
    scalarNervePower_tuple, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => G.firstRestrictPoint_conjugate L R g x

end Points

theorem scalarNerve_diagonal (s : G.Smooth) (f : G.FirstCochains) :
    G.scalarQ L s (G.nerveDiagonal f) = (G.extendField L).nerveDiagonal (G.scalarNerve L f) := by
  rw [nerveDiagonal_eq, nerveDiagonal_eq, scalarNerve_distributions, G.scalarQ_diagonal L s]

theorem scalarRegularH_comparison (s : G.Smooth) (x : G.FirstRegularH) :
    (G.extendField L).regularPoly (G.scalarRegularH L x) =
      Scalar.mapH G.polyD (G.extendField L).polyD (G.scalarQ L s) (G.scalarQ_d L s)
        (G.regularPoly x) := by
  rw [regularPoly, regularPoly, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    scalarRegularH_bar, G.scalarBarH_comparison L s]


end
end CharTwo.AffineGroup
