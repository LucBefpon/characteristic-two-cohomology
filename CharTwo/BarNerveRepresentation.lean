import CharTwo.BarNervePowerAction
import CharTwo.BarNerveComponents

/-!
# Rational representation on the total regular cochain complex
A cochain has only finitely many components. Hence the componentwise
rational action gives a coaction with values in the algebraic tensor
product on the entire cochain space.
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

abbrev FirstCochains := Bar.Nerve.Regular G.firstGroup
abbrev FirstCocycles := Bar.Nerve.Regular.Cycles G.firstGroup
abbrev FirstRegularH := Bar.Nerve.Regular.H G.firstGroup
abbrev firstD := Bar.Nerve.Regular.d G.firstGroup
abbrev firstClass := Bar.Nerve.Regular.classOf G.firstGroup
abbrev firstDegree := Bar.Nerve.Regular.grade G.firstGroup

def nerveOperator (u : G.Dual) : Module.End K G.FirstCochains where
  toFun f := {
    coeff n := (G.nervePowerAction n).rep.action u (f.coeff n)
    finite := by
      obtain ⟨N,hN⟩ := f.finite
      exact ⟨N, fun n h => by rw [hN n h, map_zero]⟩ }
  map_add' f g := by
    apply Bar.Nerve.Regular.ext
    funext n
    rw [Bar.Nerve.Regular.coeff_add]
    change (G.nervePowerAction n).rep.action u ((f+g).coeff n) = _
    rw [Bar.Nerve.Regular.coeff_add, map_add]
  map_smul' c f := by
    apply Bar.Nerve.Regular.ext
    funext n
    rw [Bar.Nerve.Regular.coeff_smul]
    change (G.nervePowerAction n).rep.action u ((c • f).coeff n) = _
    rw [Bar.Nerve.Regular.coeff_smul, map_smul]; rfl

theorem nerveOperator_coeff (u : G.Dual) (f : G.FirstCochains) (n : ℕ) :
    (G.nerveOperator u f).coeff n = (G.nervePowerAction n).rep.action u (f.coeff n) := rfl

theorem nerveOperator_one (f : G.FirstCochains) : G.nerveOperator 1 f = f := by
  apply Bar.Nerve.Regular.ext
  funext n
  rw [nerveOperator_coeff, map_one, one_apply_eq_self]

theorem nerveOperator_mul (u v : G.Dual) (f : G.FirstCochains) :
    G.nerveOperator (u*v) f = G.nerveOperator u (G.nerveOperator v f) := by
  apply Bar.Nerve.Regular.ext
  funext n
  rw [nerveOperator_coeff, nerveOperator_coeff, nerveOperator_coeff, map_mul, mul_apply_eq_comp]

open Bar.FiniteGroup

theorem nerveTensor_exists (f : G.FirstCochains) :
    ∃ t : G.FirstCochains ⊗[K] A, ∀ u : G.Dual, Bar.FiniteGroup.slice u.lin t =
      G.nerveOperator u f := by
  obtain ⟨N,hN⟩ := f.finite
  refine ⟨∑ n ∈ Finset.range (N+1),
    TensorProduct.map (Bar.Nerve.Regular.incl G.firstGroup n) LinearMap.id
      ((G.nervePowerAction n).ρ (f.coeff n)), ?_⟩
  intro u
  rw [map_sum]
  simp only [Bar.FiniteGroup.slice_map]
  apply Bar.Nerve.Regular.sum_incl (G.nerveOperator u f)
  exact fun n hn => by rw [nerveOperator_coeff, hN n hn, map_zero]

def nerveTensor : G.FirstCochains →ₗ[K] G.FirstCochains ⊗[K] A where
  toFun f := (G.nerveTensor_exists f).choose
  map_add' f g := by
    apply slice_ext_right
    intro u
    rw [map_add]
    exact ((G.nerveTensor_exists _).choose_spec (Dual.ofLin G u)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((G.nerveTensor_exists f).choose_spec (Dual.ofLin G u)).symm
        ((G.nerveTensor_exists g).choose_spec (Dual.ofLin G u)).symm))
  map_smul' c f := by
    apply slice_ext_right
    intro u
    rw [RingHom.id_apply, map_smul]
    exact ((G.nerveTensor_exists _).choose_spec (Dual.ofLin G u)).trans
      ((map_smul _ _ _).trans (congrArg (c • ·)
        ((G.nerveTensor_exists f).choose_spec (Dual.ofLin G u)).symm))

theorem nerveTensor_slice (u : G.Dual) (f : G.FirstCochains) :
    Bar.FiniteGroup.slice u.lin (G.nerveTensor f) = G.nerveOperator u f :=
  (G.nerveTensor_exists _).choose_spec u

/-- Genuine rational representation on the entire regular complex. -/
def nerveRepresentation : G.Representation G.FirstCochains where
  coact := G.nerveTensor
  counit f := (G.nerveTensor_slice 1 f).trans (G.nerveOperator_one f)
  coassoc f := by
    apply slice_ext_right
    intro v
    apply slice_ext_right
    intro u
    let a := Dual.ofLin G u
    let b := Dual.ofLin G v
    rw [Bar.FiniteGroup.slice_map]
    exact (G.nerveTensor_slice a _).trans <| by
      rw [show Bar.FiniteGroup.slice v (G.nerveTensor f) = G.nerveOperator b f from
          G.nerveTensor_slice b f, ← nerveOperator_mul, ← nerveTensor_slice]
      exact (slice_coproduct G a b _).symm

theorem nerveRepresentation_apply (u : G.Dual) (f : G.FirstCochains) :
    G.nerveRepresentation.action u f = G.nerveOperator u f := G.nerveTensor_slice _ _

theorem nerveRepresentation_coeff (u : G.Dual) (f : G.FirstCochains) (n : ℕ) :
    (G.nerveRepresentation.action u f).coeff n =
      (G.nervePowerAction n).rep.action u (f.coeff n) := by
  rw [nerveRepresentation_apply, nerveOperator_coeff]

theorem nerveRepresentation_test (g : G.Point R) (u : R →ₗ[K] K) (f : G.FirstCochains) (n : ℕ) :
    (G.nerveRepresentation.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) f).coeff n =
      CharTwo.slice u (G.nerveCoeff g f n) := by
  rw [nerveRepresentation_coeff, nervePowerAction_slice]

theorem nerveRepresentation_grade (u : G.Dual) {f : G.FirstCochains} {n : ℕ}
    (hf : f.Homogeneous n) : (G.nerveRepresentation.action u f).Homogeneous n := by
  intro m hm
  rw [nerveRepresentation_coeff, hf _ hm, map_zero]

theorem nerveRepresentation_project (n : ℕ) :
    G.nerveRepresentation.Intertwines (G.nervePowerAction n).rep
      (Bar.Nerve.Regular.project G.firstGroup n) := by
  apply (intertwines_all _ _ _).mpr
  intro u f
  rw [Bar.Nerve.Regular.project_eq, Bar.Nerve.Regular.project_eq, nerveRepresentation_coeff]


end
end CharTwo.AffineGroup
