import PhaseTwo.ManuscriptDegreesFinite

/-! # Passing from finite weight quotients to the full character lattice -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

open Polynomial

def residue {r : ℕ} (k : ℕ) : Lattice r →+ (Fin r → ZMod (2^k)) where
  toFun a i := a i
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

theorem residue_killed {r : ℕ} (k : ℕ) (a : Lattice r) : (2^k : ℕ) • residue k a = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem residue_detects {r : ℕ} (p : Group (Lattice r)) (h : ∀ k, groupMap (residue k) p = 0) :
    p = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  let m (b : Lattice r) := Finset.univ.sup fun i => (b i - a i).natAbs
  let k := p.coeff.support.sup m
  have hk : k < 2^k := Nat.lt_two_pow_self
  have ht : (groupMap (residue k) p).coeff (residue k a) = 0 := by rw [h k];rfl
  rw [group_sum,Finset.sum_filter,Finset.sum_eq_single a,ite_eq_left rfl] at ht
  · exact ht
  · intro b hb hne
    apply ite_eq_right
    intro he
    apply hne
    funext i
    have hd : (↑(2^k : ℕ) : ℤ) ∣ b i - a i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun he.symm i)
    have hle : (b i - a i).natAbs ≤ m b := Finset.le_sup (f := fun j => (b j - a j).natAbs)
      (Finset.mem_univ i)
    have hle' : m b ≤ k := Finset.le_sup (f := m) hb
    by_contra hn
    have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))
      (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_natCast] at hu
    omega
  intro ha
  rw [Finsupp.notMem_support_iff.mp ha,ite_self]

theorem detect_polynomial {r : ℕ} {p s : Polynomial (Group (Lattice r))}
    (h : ∀ k, p.map (groupMap (residue k)) = s.map (groupMap (residue k))) : p = s := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply sub_eq_zero.mp
  apply residue_detects
  intro k
  have ht := congrArg (fun f : Polynomial _ => f.coeff j) (h k)
  simp only [coeff_map] at ht
  rw [map_sub,ht,sub_self]

theorem combined {b : ℕ} {p s : Polynomial (GroupRing F)}
    (hp : p.natDegree ≤ b) (hs : s.natDegree ≤ b)
    (hf : expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p) :
    reflect b (p.map (invert F.P)) * s = X^d.D * p * reflect b (s.map (invert F.P)) := by
  apply detect_polynomial
  intro k
  exact finite_reciprocity red d (residue k) (residue_killed k) hp hs hf


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
