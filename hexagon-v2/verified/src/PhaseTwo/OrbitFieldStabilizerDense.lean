import PhaseTwo.OrbitFieldStabilizerGeometry
import PhaseTwo.SquarePairInjective

/-! # Rational representatives of the two dense orbits over splitting fields -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitField
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

/-- Dominance on the involution side concerns the orbit morphism over the field. -/
def DenseInvol (q : Invol G) : Prop :=
  Function.Injective ((G.involutionAction red.smooth).orbitAt (involutionEval q.val q.property))

theorem dense_ideal (p : Null G) : Dense red p ↔ coneIdealAt red p = ⊥ :=
  RingHom.injective_iff_ker_eq_bot ((G.coneAction red.smooth).orbitAt (atNull p)).toRingHom

theorem dense_invol_ideal (q : Invol G) : DenseInvol red q ↔ groupIdealAt red q = ⊥ :=
  RingHom.injective_iff_ker_eq_bot
    ((G.involutionAction red.smooth).orbitAt (involutionEval q.val q.property)).toRingHom

variable {p : Null G} {q : Invol G}

theorem dense_match (hp : Dense red p) (hq : DenseInvol red q) : Match red p q := by
  rw [Match,(dense_ideal red p).mp hp,(dense_invol_ideal red q).mp hq]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (SquarePair.forward_injective red)

theorem match_dense (h : Match red p q) : Dense red p ↔ DenseInvol red q := by
  rw [dense_ideal,dense_invol_ideal]
  constructor
  · intro e
    rw [← show (coneIdealAt red p).comap (SquarePair.forward red) = _ from h,e]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (SquarePair.forward_injective red)
  intro e
  rw [← (match_backward red).mp h,e]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (SquarePair.backward_injective red)

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]

theorem forms_dense {x : Null (G.extendField L)}
    (f : Forms red (coneIdealAt red p) (groupIdealAt red q) x) :
    Dense (red.extendField L) x ↔ Dense red p := by
  have e := f.cone
  rw [ConeForm,cone_eq red.smooth,cone_map] at e
  rw [← dense_extend L red p,dense_ideal,dense_ideal,e]

theorem dense_reps {x : Null (G.extendField L)} (r : HasReps red x)
    (hd : Dense (red.extendField L) x) :
    ∃ (p : Null G) (q : Invol G), Dense red p ∧ DenseInvol red q ∧ Match red p q := by
  obtain ⟨p,q,f⟩ := r.forms
  have h := forms_match red f
  have hp := (forms_dense red f).mp hd
  exact ⟨p,q,hp,(match_dense red h).mp hp,h⟩

theorem dense_split (h : SplitField.Marked G L) :
    ∃ (p : Null G) (q : Invol G), Dense red p ∧ DenseInvol red q ∧ Match red p q := by
  obtain ⟨x,_,_,hd⟩ := exists_dense (red.extendField L)
  exact dense_reps red (marked_reps red h x) hd

end
end PhaseTwo.OrbitFieldStabilizer
