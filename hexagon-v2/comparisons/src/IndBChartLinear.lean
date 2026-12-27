import IndBChartSections

/-!
Restriction to the finitely many affine charts and gluing are mutually
inverse. Linearity uses ordinary pointwise operations on regular functions.
-/
noncomputable section
namespace IndB.Cell.Atlas
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  {i : U.Hom G} {j : D.Hom G} {hj : j.ClosedImmersion}
  (L : Atlas i hj) {χ : D.NaturalCharacter}

def onChart (s : H0 hj χ R) (t : L.tags) : R ⊗[K] C :=
  s.value includeLeft (liftPoint i t.val (U.input R))

theorem onChart_eval (s : H0 hj χ R) (f : R →ₐ[K] S) (t : L.tags) (u : U.Point S) :
    eval f u (L.onChart s t) = s.value f (liftPoint i t.val u) := by
  let a := productMap f u.eval
  have e : a.comp (includeLeft : R →ₐ[K] R ⊗[K] C) = f :=
    AlgHom.ext (product_left f u.eval)
  have e' : Point.extend a (U.input R) = u := Point.ext (AlgHom.ext (product_right f u.eval))
  exact (s.natural includeLeft a (liftPoint i t.val (U.input R))).trans
    (by rw [lift_extend,e,e'])

theorem onChart_frame (s : H0 hj χ R) (f : R →ₐ[K] S) (t : L.tags) (u : U.Point S) :
    s.morphism.app f (chart i hj t.val u) =
      lineChart i hj χ t.val (u,eval f u (L.onChart s t)) := by
  rw [onChart_eval]
  exact s.in_frame f _

def readCharts (s : H0 hj χ R) : L.regular χ R := by
  refine ⟨L.onChart s,?_⟩
  intro S _ _ f t r u v e
  apply (transition_formula χ e _ _).mp
  rw [←L.onChart_frame,←L.onChart_frame,e]

theorem assemble_read (s : H0 hj χ R) : assemble (L.readCharts s) = s := by
  apply H0.ext
  intro S _ _ f g
  have he : s.morphism.app f (flag hj g) =
      (assemble (L.readCharts s)).morphism.app f (flag hj g) := by
    apply (glue (L.readCharts s) f (flag hj g)).choose_spec.2
    intro T _ _ a t u hu
    rw [s.morphism.natural,hu]
    exact L.onChart_frame s (a.comp f) t u
  apply frame_injective hj χ g
  rw [←H0.in_frame,←H0.in_frame,he]

theorem assemble_eval (x : L.regular χ R) (f : R →ₐ[K] S) (t : L.tags) (u : U.Point S) :
    (assemble x).value f (liftPoint i t.val u) = eval f u (x.val t) := by
  apply frame_injective hj χ _
  rw [←H0.in_frame]
  exact (glue x f (chart i hj t.val u)).choose_spec.1 (AlgHom.id K S) t u rfl

theorem read_assemble (x : L.regular χ R) : L.readCharts (assemble x) = x := by
  apply Subtype.ext
  funext t
  change L.onChart (assemble x) t = x.val t
  rw [onChart,L.assemble_eval,eval_generic]

def chartLinear (χ : D.NaturalCharacter) (R : Type) [CommRing R] [Algebra K R] :
    H0 hj χ R ≃ₗ[R] L.regular χ R where
  toFun := L.readCharts
  invFun := assemble
  left_inv := L.assemble_read
  right_inv := L.read_assemble
  map_add' s v := by
    apply Subtype.ext
    funext t
    change L.onChart (s + v) t = L.onChart s t + L.onChart v t
    rw [onChart,onChart,onChart,H0.value_add]
  map_smul' r s := by
    apply Subtype.ext
    funext t
    change L.onChart (r • s) t = r • L.onChart s t
    rw [onChart,onChart,H0.value_smul,Algebra.smul_def]
    rfl

#print axioms chartLinear
#print axioms onChart_eval
#print axioms assemble_eval
end IndB.Cell.Atlas
