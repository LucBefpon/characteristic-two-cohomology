import SpinDiagonalCentral
import SpinTorusCriterion

/-!
# Simple connectedness of the graph via the spinor torus
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (DiagonalTest)
open DerivedCover
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K] {k l : Fin n} (h : k ≠ l)

theorem diagonal_entry (x : Bits n) :
    ∃ a : ring K n alt, ∀ t, ((torus alt K h).hom K t).eval a = (weight k t x).val := by
  let m := linear K n alt
  refine ⟨m.rep _ (group K n alt).generic x x,fun t => ?_⟩
  have he := m.at_point ((torus alt K h).hom K t)
  rw [show m = linear K n alt from rfl,torus_diag] at he
  exact (congrArg (fun M : Mat n K => M x x) he).trans (Matrix.diagonal_apply_eq _ _)

theorem read (i : Fin n) :
    ∃ a : ring K n alt, ∀ t, ((torus alt K h).hom K t).eval a = (t i).val := by
  by_cases e : i = k
  · obtain ⟨a,ha⟩ := diagonal_entry (alt := alt) (K := K) h (allOnes n)
    exact ⟨a,fun t => by rw [ha,e,weight_top]⟩
  obtain ⟨a,ha⟩ := diagonal_entry (alt := alt) (K := K) h (flip i (allOnes n))
  obtain ⟨b,hb⟩ := diagonal_entry (alt := alt) (K := K) h (complement n (allOnes n))
  exact ⟨a*b,fun t => by rw [map_mul,ha,hb,weight_bottom,weight_one_bit e,
    Units.val_mul,mul_right_comm,Units.mul_inv,one_mul]⟩

theorem central (x : (group K n alt).Point K)
    (hc : ∀ t, (torus alt K h).hom K t * x = x * (torus alt K h).hom K t) :
    x ∈ ((torus alt K h).hom K).range := by
  let P := (linear K n alt).rep K x
  let d (a : Bits n) := P a a
  have hd : P = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst b; rw [Matrix.diagonal_apply_eq]
    obtain ⟨t,ht⟩ := distinct_weights (K := K) k hab
    have he := congrArg ((linear K n alt).rep K) (hc t)
    rw [map_mul,map_mul,torus_diag] at he
    have hh := congrArg (fun M : Mat n K => M a b) he
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm ((linear K n alt).rep K x a b),
      ← sub_eq_zero,← sub_mul] at hh
    rw [Matrix.diagonal_apply,ite_eq_right hab]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht)
  have hp : Realizes P (toMatrix ((π K n alt).point x)) := (linear K n alt).realizes x
  rw [hd] at hp
  obtain ⟨t,ht⟩ := diagonal_parameters k hp
  refine ⟨t,faithful ?_⟩
  rw [torus_diag]
  exact (congrArg Matrix.diagonal (funext ht)).symm.trans hd.symm

theorem torus_test : DiagonalTest (torus alt K h) :=
  ⟨read h,central h,fun _ _ _ t => (torus_word alt K h t).choose_spec.1⟩

theorem source (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (alt : Bool) (hn : 2 ≤ n) :
    Semisimple (group K n alt) ∧ SimplyConnected (group K n alt) := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have h : u ≠ v := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact (torus_test h).source (isogeny K (by omega) (fun _ => hn)).2

theorem schemeCover (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (alt : Bool) (hn : 2 ≤ n) :
    SchemeCover (π K n alt) := by
  obtain ⟨hs,hc⟩ := source K alt hn
  exact ⟨hs.reductive,(isogeny K (by omega) (fun _ => hn)).1,hc⟩

#print axioms torus_test
#print axioms source
#print axioms schemeCover

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
