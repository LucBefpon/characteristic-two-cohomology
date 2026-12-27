import CharTwo.BarAlternateProduct
import CharTwo.BarExtDegree

/-!
# Identification with the normalized, coinduced resolution

For this particular model, the general endomorphism quotient with
composition and its grading coincide definitionally with the ones
used by the manuscript theorem. Thus the comparison for arbitrary
resolutions applies to exactly those declarations.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A] [Module.Finite K A]
  (ε : A →ₐ[K] K)

def standard : Model ε where
  space := I ε
  term := term ε
  independent := term_independent ε
  exhaustive := term_exhaustive ε
  d := δ ε
  up := fun _ _ hx => δ_mem ε hx
  start := (term ε 0).subtype.comp (start ε)
  first := fun c => (start ε c).property
  mono := Subtype.val_injective.comp (start_injective ε)
  exact₀ := by
    intro x hx
    let y : term ε 0 := ⟨x,hx⟩
    have he : δ ε x = 0 ↔ y ∈ LinearMap.ker (differential ε 0) :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (LinearMap.mem_ker.mp h)⟩
    rw [he,← exact_first]
    exact ⟨fun ⟨c,h⟩ => ⟨c,congrArg Subtype.val h⟩,fun ⟨c,h⟩ => ⟨c,Subtype.ext h⟩⟩
  exact := by
    intro n x hx
    let y : term ε (n+1) := ⟨x,hx⟩
    have he : δ ε x = 0 ↔ y ∈ LinearMap.ker (differential ε (n+1)) :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (LinearMap.mem_ker.mp h)⟩
    rw [he,← exact_next]
    exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,congrArg Subtype.val h⟩,
      fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,Subtype.ext h⟩⟩
  injective := term_injective ε

theorem standard_cycles : (standard ε).cycles = chainMaps ε := rfl

theorem standard_nullMaps : (standard ε).nullMaps = nullMaps ε := rfl

theorem standard_cls : (standard ε).cls = homotopyClass ε := rfl

theorem standard_grade (q : ℕ) : (standard ε).grade q = extDegree ε q := rfl

variable {ε} (R : Model ε)

def derived : Ext ε ≃ₐ[K] R.Ext := (standard ε).equiv R

def bar : augmented ε ≃ₐ[K] R.Ext := (extEquiv ε).trans (derived R)

theorem derived_degree (q : ℕ) :
    (extDegree ε q).map (derived R).toLinearMap = R.grade q :=
  (standard ε).equiv_grade R q

theorem bar_degree (q : ℕ) :
    (degree K (V ε) q).map (bar R).toLinearMap = R.grade q := by
  rw [← derived_degree R,← extEquiv_degree,bar,AlgEquiv.trans_toLinearMap,Submodule.map_comp]

theorem derived_cls (u : (standard ε).Comparison R) (v : R.Comparison (standard ε))
    (F : chainMaps ε) :
    derived R (homotopyClass ε F) = R.cls (u.conjugate v F) :=
  (standard ε).equiv_cls R u v F

theorem bar_cls (u : (standard ε).Comparison R) (v : R.Comparison (standard ε))
    (z : cycles K (V ε)) :
    bar R (cls K (V ε) z) = R.cls (u.conjugate v (liftCycles ε z)) :=
  derived_cls R u v _

theorem bar_cup (u : (standard ε).Comparison R) (v : R.Comparison (standard ε))
    (z w : cycles K (V ε)) :
    bar R (cls K (V ε) (z*w)) =
      R.cls (u.conjugate v (liftCycles ε z) * u.conjugate v (liftCycles ε w)) := by
  rw [map_mul,map_mul,bar_cls R u v,bar_cls R u v,map_mul]

theorem derived_iff (u : (standard ε).Comparison R) {q : ℕ}
    {F : chainMaps ε} {G : R.cycles} (hF : Raises ε F.val q) (hG : R.Raises R G.val q) :
    derived R (homotopyClass ε F) = R.cls G ↔
      (standard ε).GradedHomotopic R q (u.map.comp F.val) (G.val.comp u.map) :=
  (standard ε).equiv_iff_graded R u hF hG

theorem bar_trans (S : Model ε) : (bar R).trans (R.equiv S) = bar S :=
  AlgEquiv.ext fun x => DFunLike.congr_fun ((standard ε).equiv_trans R S) (extEquiv ε x)

end
end CharTwo.Bar.Alternate
