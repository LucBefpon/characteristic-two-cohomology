import CharTwo.BarFiniteYonedaHom

/-!
# Families of maps between finite terms

A shift is a chain map written entirely as intertwiners between
individual finite terms. The target of the component at n is indexed
by p+n, so its value on a degree q cocycle has degree p+q. Passing to
and from maps on the direct sum preserves each component.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G

namespace FiniteResolution
variable (J : FiniteResolution G)


structure Shift (p : ℕ) where
  map : ∀ n, (J.obj n).space →ₗ[K] (J.obj (p+n)).space
  equivariant : ∀ n, (J.obj n).rep.Intertwines (J.obj (p+n)).rep (map n)
  chain : ∀ n x, J.d (p+n) (map n x) = map (n+1) (J.d n x)

attribute [local instance] Alternate.Rep.action Alternate.Rep.tower

namespace Shift
variable {J} (T : J.Shift p)

def component (n : ℕ) : (J.obj n).space →ₗ[G.Dual] (J.obj (p+n)).space where
  toFun := T.map n
  map_add' := map_add _
  map_smul' u x := ((Comodule.intertwines_iff _ _ _).mp (T.equivariant n) u x).symm

def linear : J.model.Arrow J.model :=
  DirectSum.toModule G.Dual ℕ J.model.space
    (fun n => (J.all.terms.incl (p+n)).comp (T.component n))

theorem linear_apply (n : ℕ) (x : (J.obj n).space) :
    T.linear (J.all.inclusion n x) = J.all.inclusion (p+n) (T.map n x) :=
  DirectSum.toModule_lof _ _ _

theorem linear_degree : J.model.Raises J.model T.linear p := by
  rintro n _ ⟨x,rfl⟩
  rw [Nat.add_comm n p]
  exact ⟨T.map n x,(T.linear_apply n x).symm⟩

theorem linear_chain : J.model.Chain J.model T.linear := by
  intro x
  change J.all.terms.Sum at x
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (J.model.d.comp T.linear)).trans (map_zero (T.linear.comp J.model.d)).symm
  | add x y hx hy =>
    exact (map_add (J.model.d.comp T.linear) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (T.linear.comp J.model.d) x y).symm)
  | of n x =>
    change J.model.d (T.linear (J.all.inclusion n x)) = T.linear (J.model.d (J.all.inclusion n x))
    erw [T.linear_apply,J.all.inclusion_d,J.all.inclusion_d,T.linear_apply,T.chain]
    rfl

variable [CharP K 2]

def cycle : J.model.cycles := ⟨T.linear,(J.model.chain_iff _ _).mpr T.linear_chain⟩

theorem cycle_apply (n : ℕ) (x : (J.obj n).space) :
    T.cycle.val (J.all.inclusion n x) = J.all.inclusion (p+n) (T.map n x) := T.linear_apply n x

end Shift

variable [CharP K 2]

def component (F : J.model.cycles) (p n : ℕ) :
    (J.obj n).space →ₗ[G.Dual] (J.obj (p+n)).space :=
  (J.all.terms.coord (p+n)).comp (F.val.comp (J.all.terms.incl n))

theorem component_apply (F : J.model.cycles) (hF : J.model.Raises J.model F.val p)
    (n : ℕ) (x : (J.obj n).space) :
    J.all.inclusion (p+n) (J.component F p n x) = F.val (J.all.inclusion n x) := by
  have hx := hF n (J.all.inclusion n x) (J.all.terms.incl_mem n x)
  rw [Nat.add_comm n p] at hx
  obtain ⟨y,hy⟩ := hx
  change J.all.terms.incl (p+n) (J.all.terms.coord (p+n) (F.val (J.all.inclusion n x))) = _
  rw [← hy,J.all.terms.coord_incl]

def shift (F : J.model.cycles) (hF : J.model.Raises J.model F.val p) : J.Shift p where
  map n := (J.component F p n).restrictScalars K
  equivariant n := by
    rw [← (J.obj n).rational,← (J.obj (p+n)).rational]
    exact equivariant G _
  chain n x := by
    apply J.all.inclusion_injective (p+n+1)
    change J.all.inclusion _ (J.d (p+n) (J.component F p n x)) =
      J.all.inclusion (p+(n+1)) (J.component F p (n+1) (J.d n x))
    erw [← J.all.inclusion_d,J.component_apply F hF,J.component_apply F hF,
      ← J.all.inclusion_d,J.model.closed F]

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
