import PhaseTwo.DerivedCoverSource

/-!
# Realization above the actual derived subgroup
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

namespace Principal
variable (q : Principal d)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

variable [IsDomain A] [IsIntegrallyClosed A]

/-- The covering coefficients extend all simple-coordinate inverses on
the chosen abstract torus. -/
structure Matches (D : Realization (Hull.scheme (_root_.commutator (G.Point K))) (Node d) q.X) :
    Prop where
  onto : Function.Surjective D.π
  above : ∀ z, (Hull.incl _).point (D.π (q.torusX z)) = scTorusMap d K z
  value : ∀ i z, D.c i (q.torusX z) = ↑((z i)⁻¹)

theorem realize (red : G.Reductive) :
    ∃ D : Realization (Hull.scheme (_root_.commutator (G.Point K))) (Node d) q.X, q.Matches D := by
  let U := _root_.commutator (G.Point K)
  let H := Hull.scheme U
  let e := Hull.incl U
  obtain ⟨π,hπ,he⟩ := q.projection red
  have hg (x : q.X) (a : A) : (π x).eval (e.pull a) = x.val.g.eval a :=
    congrArg (fun g : G.Point K => g.eval a) (he x)
  have hp (g : G.Point K) (a : A) : G.ε (G.rightPull g a) = g.eval a := by
    change G.regular (G.regularR g a) 1 = _
    rw [G.regular_right,one_mul]
    rfl
  have hf (i : Node d) (y : q.X) :
      ∃ b, H.ε b = Lift.coeff i y.val ∧
      ∀ x : q.X, Lift.coeff i (x*y).val * (π x).eval (e.pull (q.P.f i)) =
        Lift.coeff i x.val * (π x).eval b := by
    refine ⟨e.pull (y.val.u i),e.counit _,fun x => ?_⟩
    have h := congrArg G.ε (Lift.mul_u x.val y.val i)
    rw [map_mul,map_mul,hp,hp,mul_comm] at h
    rw [hg,hg]
    exact h
  let D : Realization H (Node d) q.X :=
    { n := q.P.n
      pos := q.P.pos
      π := π
      f := fun i => e.pull (q.P.f i)
      norm := fun i => (e.counit _).trans (q.P.norm i)
      c := fun i x => Lift.coeff i x.val
      one := q.P.norm
      power := fun i x => (Lift.coeff_power i x.val).trans (hg x _).symm
      factor := hf
      frame := fun i => (Lift.frame i q.X.subtype).some }
  refine ⟨D,hπ,fun z => he (q.torusX z),fun i z => ?_⟩
  change G.ε (((z i)⁻¹ : Kˣ).val • q.P.f i) = _
  rw [map_smul,q.P.norm,smul_eq_mul,mul_one]

end Principal
end
end PhaseTwo.DerivedCover

