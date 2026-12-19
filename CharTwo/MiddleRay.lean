import CharTwo.MiddleShift
import CharTwo.IntegralRay

/-! # The two-sided lifting condition as a graded algebra along one ray -/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


open Polynomial

def leftPieces (a : F.P) (y : A) : Submodule K A where
  carrier := {x | q.Lifts a x y}
  zero_mem' := Lifts.zero _ _ _
  add_mem' := fun hx hy => Lifts.add hx hy
  smul_mem' := fun k _ hx => Lifts.smul hx k

include q in
theorem root_sum_mem : d.rootSum ∈ d.Γ := (d.mem_Γ _).mpr q.opposes.sum_fixed

omit [IsAlgClosed K] in
theorem sum_weight (k l m n : ℕ) (a : F.P) :
    (k+l) • d.rootSum + (m+n) • a =
    (k • d.rootSum + m • a) + (l • d.rootSum + n • a) := by
  rw [add_smul,add_smul,add_add_add_comm]

include q in
theorem sum_proper (k l m n : ℕ) (a : F.P) :
    d.properHeight ((k • d.rootSum + m • a) + (l • d.rootSum + n • a)) =
      d.properHeight (k • d.rootSum + m • a) + d.properHeight (l • d.rootSum + n • a) := by
  rw [← sum_weight,q.expansion.proper_shift (d.Γ.nsmul_mem q.root_sum_mem _),
    q.expansion.proper_shift (d.Γ.nsmul_mem q.root_sum_mem _),
    q.expansion.proper_shift (d.Γ.nsmul_mem q.root_sum_mem _),add_smul,add_smul,
    proper_ray,proper_ray,add_add_add_comm]

variable [CharP K 2] (h : q.parameters.RootSpaces)

include h in
theorem shift_unit (k : ℕ) : q.Lifts (k • d.rootSum) 1 1 :=
  (q.single_minor (q.realizes ⟨_,d.Λ.nsmul_mem (q.rho_mem h) k⟩)).lifts

def ray (a : F.P) (y : A) : Ray K A where
  piece k m := q.leftPieces (k • d.rootSum + m • a) (y^m)
  unit k := by
    change q.Lifts _ 1 _
    rw [zero_smul,add_zero,pow_zero]
    exact q.shift_unit h k
  mul := by
    intro k l n m x z hx hz
    change q.Lifts _ (x*z) _
    rw [sum_weight,pow_add]
    exact Lifts.mul hx hz (q.sum_proper k l n m a)

theorem ray_piece (k m : ℕ) : x ∈ (q.ray h a y).piece k m ↔
    q.Lifts (k • d.rootSum + m • a) x (y^m) := Iff.rfl

theorem ray_generator (hx : F.Minor a x) (hy : y ∈ d.inducedSpace (-d.w₀ a))
    (g : G.Point K) : C (Arc.leftPull g x) * X ∈ (q.ray h a y).algebra := by
  apply Ray.generator
  rw [ray_piece,zero_smul,zero_add,one_smul,pow_one]
  exact q.lifts_translate hx hy g

theorem uniform (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (hn : y ≠ 0)
    (hi : IsIntegral (q.ray h a y).algebra (C x * X)) :
    ∃ k : ℕ, ∀ n : ℕ, q.Lifts (k • d.rootSum + n • a) (x^n) (y^n) := by
  obtain ⟨l,hl⟩ := q.first_shift h ha hx hy hn
  exact (q.ray h a y).uniform (k := l) (by rw [ray_piece,one_smul,pow_one];exact hl) hi

end
end CharTwo.AffineGroup.Flag.Data.SectionData
