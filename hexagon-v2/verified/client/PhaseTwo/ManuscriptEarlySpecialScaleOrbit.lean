import PhaseTwo.ManuscriptEarlySpecialScaleParts
import PhaseTwo.ManuscriptEarlySpecialSmall
import PhaseTwo.ManuscriptEarlySpecialOrbitIso

/-! # The scheme-center fixed subrings on both rank closures -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

open CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit (firstUntwist)

variable {B : Type} [CommRing B] [Algebra K B] {X : (group K n).AlgebraAction B}
    {f : Cup K n →ₐ[K] Untwist K X.firstInvariants} {φ : N K n →ₐ[K] B}

theorem fixed_test
    (he : PointEquivariant (onCup K n) (firstUntwist X (reductive K n).smooth) f)
    (hf : Function.Surjective f) (hp : Function.Surjective φ)
    (hr : ∀ a, (Untwist.val (f (sq K n a))).val = φ a ^ 2)
    (hc : X.lieInvariants = squares K B ∨ ∃ s : ℕ, 2*s = n+1)
    (z : Untwist K X.firstInvariants) :
    z ∈ centralFixed (firstUntwist X (reductive K n).smooth) ↔ (Untwist.val z).val ∈ squares K B := by
  constructor
  · intro hz
    rcases hc with hc|⟨s,hs⟩
    · rw [← hc,← first_eq_lie]
      exact (Untwist.val z).property
    obtain ⟨a,rfl⟩ := (scale_quotient K hs he hf _).mp hz
    rw [hr]
    exact sq_mem K _
  intro hz
  obtain ⟨y,hy⟩ := (mem_squares_iff _).mp hz
  obtain ⟨a,rfl⟩ := hp y
  have hv : f (sq K n a) = z :=
    (Untwist.of K _).symm.injective (Subtype.ext ((hr a).trans hy))
  rw [← hv]
  exact scale_image K he (scale_sq K a)

theorem translate_cup (v : Cup K n) :
    translate K ((group K n).evalT (PhaseTwo.splitting (reductive K n)
      ((group K n).barExt (Untwist.val v)))) = readCup K n v := by
  apply cone_ext
  intro x
  rw [translate_pull K,PhaseTwo.splitting_closed,evalT_eq_tateEvaluation (reductive K n),
    expPoint_pullback_eq_splitting,(reductive K n).extEvaluation_bar]
  rfl

theorem group_square (x : Null (group K n)) (a : N K n) :
    (Untwist.val (groupU (reductive K n) x (sq K n a))).val =
      groupRes (reductive K n) x ((translateIso K n).symm a) ^ 2 := by
  change (cupG (reductive K n) x (Untwist.val (sq K n a))).val = _
  rw [cupG_apply,← map_pow]
  congr 1
  apply (translate_pull K).injective
  rw [translate_cup,read_square,map_pow]
  exact congrArg (fun z => z^2) ((translateIso K n).apply_symm_apply a).symm

theorem center_lie (x : Null (group K n)) (z : Untwist K (lieRing (reductive K n) x)) :
    z ∈ centralFixed (firstUntwist (lieAct (reductive K n) x) (reductive K n).smooth) ↔
      (Untwist.val z).val ∈ squares K (AstraSprint.Orbit.Coord x.property) := by
  refine fixed_test K (lieU_equiv (reductive K n) x) (lieU_surj (reductive K n) x)
    (AstraSprint.Orbit.quotient_surjective x.property) (fun a => ?_) ?_ z
  · change (cupL (reductive K n) x (Untwist.val (sq K n a))).val = _
    rw [cupL_apply,Special.square_eval,map_pow]
  rcases (rank_bound K x).lt_or_eq with h|h
  · exact Or.inl (small K x h).1
  exact Or.inr ⟨_,h⟩

theorem center_group (x : Null (group K n)) (z : Untwist K (groupRing (reductive K n) x)) :
    z ∈ centralFixed (firstUntwist (groupAction (reductive K n) x) (reductive K n).smooth) ↔
      (Untwist.val z).val ∈ squares K (GroupCoord (reductive K n) x) := by
  refine fixed_test K (groupU_equiv (reductive K n) x) (groupU_surj (reductive K n) x)
    (φ := (groupRes (reductive K n) x).comp (translateIso K n).symm.toAlgHom)
    ((Ideal.Quotient.mkₐ_surjective K _).comp (translateIso K n).symm.surjective)
    (group_square K x) ?_ z
  rcases (rank_bound K x).lt_or_eq with h|h
  · exact Or.inl (small K x h).2.1
  exact Or.inr ⟨_,h⟩

end
end PhaseTwo.Manuscript.Special
