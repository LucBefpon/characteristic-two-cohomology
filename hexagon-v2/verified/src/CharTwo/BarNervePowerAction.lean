import CharTwo.BarNerveFirst

/-!
# A rational action on the regular functions in every cochain degree
The action on the power is simultaneous conjugation on its ordered
factors. Evaluation on the universal tuple gives the coaction.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

/-- Substitution on tuples, given as a point of the power. -/
def nerveTuple (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R) :
    Power K G.First n →ₐ[K] R :=
  atTuple ((tuple G.firstGroup n p).map (G.nerveConjugate g)) (by simp)

theorem nerveTuple_list (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R) :
    tuple G.firstGroup n (G.nerveTuple n p g) =
      (tuple G.firstGroup n p).map (G.nerveConjugate g) :=
  congrArg Subtype.val ((pointsEquiv G.firstGroup R n).apply_symm_apply
    ⟨(tuple G.firstGroup n p).map (G.nerveConjugate g), by simp⟩)

theorem nerveTuple_ext {n : ℕ} {p q : Power K G.First n →ₐ[K] R}
    (e : tuple G.firstGroup n p = tuple G.firstGroup n q) : p = q :=
  (pointsEquiv G.firstGroup R n).injective (Subtype.ext e)

theorem nerveTuple_natural (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R)
    (r : R →ₐ[K] S) :
    r.comp (G.nerveTuple n p g) = G.nerveTuple n (r.comp p) (Point.extend r g) := by
  apply G.nerveTuple_ext
  rw [tuple_comp, nerveTuple_list, nerveTuple_list, tuple_comp, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => G.nerveConjugate_natural g x r

/-- Coaction on functions on the power. -/
def nerveCoaction (n : ℕ) : Power K G.First n →ₐ[K] Power K G.First n ⊗[K] A :=
  G.nerveTuple n includeLeft ⟨includeRight⟩

theorem nerveCoaction_point (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R) :
    actValue (G.nerveCoaction n) p g = G.nerveTuple n p g := by
  rw [actValue, nerveCoaction, nerveTuple_natural, Bar.Nerve.product_left]
  have e : Point.extend (productMap p g.eval) (⟨includeRight⟩ : G.Point _) = g :=
    Point.ext (Bar.Nerve.product_right _ _)
  rw [e]

/-- This is a scheme action on the degree-n coordinate ring, including
the degree-zero power. Its associated representation acts on cochains. -/
def nervePowerAction (n : ℕ) : G.AlgebraAction (Power K G.First n) where
  ρ := G.nerveCoaction n
  one p := by
    rw [nerveCoaction_point]
    apply G.nerveTuple_ext
    rw [nerveTuple_list, show G.nerveConjugate 1 = id from funext G.nerveConjugate_id,
      List.map_id]
  mul p g h := by
    rw [nerveCoaction_point, nerveCoaction_point, nerveCoaction_point]
    apply G.nerveTuple_ext
    rw [nerveTuple_list, nerveTuple_list, nerveTuple_list, List.map_map]
    exact List.map_congr_left fun x _ => G.nerveConjugate_comp g h x

theorem nervePowerAction_point (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R) :
    tuple G.firstGroup n ((G.nervePowerAction n).point p g) =
      (tuple G.firstGroup n p).map (G.nerveConjugate g) := by
  rw [AlgebraAction.point, nervePowerAction, nerveCoaction_point, nerveTuple_list]

theorem nervePowerAction_eval (n : ℕ) (p : Power K G.First n →ₐ[K] R) (g : G.Point R)
    (f : Bar.Nerve.Regular G.firstGroup) :
    (G.nervePowerAction n).point p g (f.coeff n) =
      f.eval ((tuple G.firstGroup n p).map (G.nerveConjugate g)) := by
  rw [← nervePowerAction_point, Bar.Nerve.Regular.eval_hom]

theorem nerveCoeff_action (g : G.Point R) (f : Bar.Nerve.Regular G.firstGroup) (n : ℕ) :
    G.nerveCoeff g f n =
      productMap includeRight (includeLeft.comp g.eval) ((G.nervePowerAction n).ρ (f.coeff n)) := by
  let p : Power K G.First n →ₐ[K] R ⊗[K] Power K G.First n := includeRight
  let h := Point.extend (includeLeft : R →ₐ[K] R ⊗[K] Power K G.First n) g
  change _ = (G.nervePowerAction n).point p h (f.coeff n)
  rw [nervePowerAction_eval, nerveCoeff, familyCoeff]
  have he : (tuple G.firstGroup n (AlgHom.id K (Power K G.First n))).map (Point.extend p) =
      tuple G.firstGroup n p := by rw [← tuple_comp, AlgHom.comp_id]
  rw [← he, List.map_map]
  rfl

theorem nervePowerAction_slice (g : G.Point R) (u : R →ₗ[K] K)
    (f : Bar.Nerve.Regular G.firstGroup) (n : ℕ) :
    (G.nervePowerAction n).rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) (f.coeff n) =
      slice u (G.nerveCoeff g f n) := by
  rw [nerveCoeff_action]
  change Bar.FiniteGroup.slice (u.comp g.eval.toLinearMap) ((G.nervePowerAction n).ρ _) = _
  generalize (G.nervePowerAction n).ρ (f.coeff n) = t
  induction t using TensorProduct.inductionOn with
  | tmul a c =>
    rw [Bar.FiniteGroup.slice_simple, productMap_apply_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, slice_tmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]


end
end CharTwo.AffineGroup
