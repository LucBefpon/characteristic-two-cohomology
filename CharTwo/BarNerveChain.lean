import CharTwo.BarNerveRepresentation
import CharTwo.BarNerveNaturality

/-!
# The rational action on the full regular complex is by chain maps
The explicit projection onto the normalized subcomplex and the
normalization homotopy are also equivariant.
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

omit [Algebra.FiniteType K A] in
theorem nerve_over_mul (g : G.Point R) (x y : G.firstGroup.Point S) :
    over G.barFirstMap g.eval (x*y) =
      over G.barFirstMap g.eval x * over G.barFirstMap g.eval y := by
  rw [over, map_mul]
  exact G.nerveConjugate_mul (Point.extend (includeLeft : R →ₐ[K] R ⊗[K] S) g) _ _

/-- All coefficient tests of the action are evaluated by simultaneous
conjugation, with the argument and parameter kept in separate factors. -/
theorem nerveRepresentation_eval (g : G.Point R) (u : R →ₗ[K] K) (f : G.FirstCochains)
    (l : List (G.firstGroup.Point S)) :
    (G.nerveRepresentation.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) f).eval l =
      slice u (f.eval (l.map (over G.barFirstMap g.eval))) :=
  eval_sliced G.barFirstMap g.eval u (G.nerveRepresentation_test g u f) l

theorem nerveRepresentation_generic (u : G.Dual) (f : G.FirstCochains)
    (l : List (G.firstGroup.Point S)) :
    (G.nerveRepresentation.action u f).eval l =
      slice u.lin (f.eval (l.map (over G.barFirstMap G.generic.eval))) :=
  G.nerveRepresentation_eval G.generic u.lin f l

theorem nerveRepresentation_d (u : G.Dual) (f : G.FirstCochains) :
    G.nerveRepresentation.action u (G.firstD f) =
      G.firstD (G.nerveRepresentation.action u f) := by
  apply Bar.Nerve.Regular.eval_ext
  intro S _ _ l
  rw [nerveRepresentation_generic, firstD, Bar.Nerve.Regular.eval_d, Bar.Nerve.Regular.eval_d]
  exact faces_map _ _ (G.nerve_over_mul _) (fun t => (G.nerveRepresentation_generic u f t).symm) _

theorem nerve_d_intertwines :
    G.nerveRepresentation.Intertwines G.nerveRepresentation G.firstD :=
  (Bar.FiniteGroup.intertwines_all _ _ _).mpr (G.nerveRepresentation_d)

theorem nerveRepresentation_hom (u : G.Dual) (f : G.FirstCochains) :
    G.nerveRepresentation.action u (regularHom G.firstGroup f) =
      regularHom G.firstGroup (G.nerveRepresentation.action u f) := by
  apply Bar.Nerve.Regular.eval_ext
  intro S _ _ l
  rw [nerveRepresentation_generic, regularHom_eval, regularHom_eval]
  exact degeneracy_map _ _ (G.nerve_over_one _)
    (fun t => (G.nerveRepresentation_generic u f t).symm) _

theorem nerveRepresentation_projector (u : G.Dual) (f : G.FirstCochains) :
    G.nerveRepresentation.action u (realizeBar G.firstGroup (distributions G.firstGroup f)) =
      realizeBar G.firstGroup (distributions G.firstGroup (G.nerveRepresentation.action u f)) := by
  apply (show Function.Injective (fun a : G.FirstCochains =>
    G.nerveRepresentation.action u f - a) from sub_right_injective)
  dsimp only
  rw [← map_sub, regularNormalization, regularNormalization, map_add]
  change G.nerveRepresentation.action u (G.firstD _) +
    G.nerveRepresentation.action u (regularHom _ (G.firstD _)) = G.firstD _ + regularHom _ (G.firstD _)
  rw [nerveRepresentation_d, nerveRepresentation_hom, nerveRepresentation_hom,
    nerveRepresentation_d]

theorem nerveRepresentation_normalized (u : G.Dual) {f : G.FirstCochains}
    (hf : f.Normalized) : (G.nerveRepresentation.action u f).Normalized := by
  rw [← realize_distributions_iff, ← nerveRepresentation_projector,
    (realize_distributions_iff _).mpr hf]

variable {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)

theorem nerveRepresentation_bar_test (g : G.Point R) (u : R →ₗ[K] K) (z : Bar.Cochain K G.Aug) :
    G.nerveRepresentation.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (realizeBar G.firstGroup z) =
    realizeBar G.firstGroup (Bar.Relative.pull b (G.barTestMatrix b g) u z) := by
  apply Bar.Nerve.Regular.ext
  funext n
  rw [nerveRepresentation_test, nerveCoeff_slice G b]

theorem distributions_conjugate (g : G.Point R) (u : R →ₗ[K] K) (f : G.FirstCochains) :
    distributions G.firstGroup
      (G.nerveRepresentation.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) f) =
    Bar.Relative.pull b (G.barTestMatrix b g) u (distributions G.firstGroup f) := by
  apply realizeBar_injective G.firstGroup
  rw [← nerveRepresentation_projector, nerveRepresentation_bar_test G b]


end
end CharTwo.AffineGroup
