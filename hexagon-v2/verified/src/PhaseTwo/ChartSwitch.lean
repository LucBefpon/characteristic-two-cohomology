import PhaseTwo.ChartComplement

/-!
# Changing representatives of the two-element root orbits

At an open normalizer we want all left and right motions to belong to
the positive Borel. Interchanging the two lines in any subset of pairs
only interchanges and negates the corresponding tangent coordinates.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

variable {ι : Type} [Fintype ι]

def switched (n : G.Point K) (v : ι → G.lie) (P : ι → Prop) [DecidablePred P] (i : ι) :=
  if P i then v i else localAd n (v i)

def swapSide (P : ι → Prop) [DecidablePred P] (a b : ι → K) (i : ι) :=
  if P i then a i else -b i

def turn (N : AffineGroup K B) (P : ι → Prop) [DecidablePred P]
    (z : (ι → K) × N.lie × (ι → K)) : (ι → K) × N.lie × (ι → K) :=
  (swapSide P z.1 z.2.2,z.2.1,swapSide P z.2.2 z.1)

omit [Fintype ι] in
theorem turn_twice (N : AffineGroup K B) (P : ι → Prop) [DecidablePred P] :
    Function.Involutive (turn N P) := by
  rintro ⟨a,z,b⟩
  refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun i => ?_)) <;>
    by_cases h : P i <;> simp only [turn,swapSide,h,ite_true,ite_false,neg_neg]

theorem switch_eq {n : G.Point K} (hi : n^2 = 1)
    (v : ι → G.lie) (P : ι → Prop) [DecidablePred P] (a b : ι → K) :
    combine (switched n v P) a - localAd n (combine (switched n v P) b) =
    combine v (swapSide P a b) - localAd n (combine v (swapSide P b a)) := by
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : P i
  · simp only [switched,swapSide,ite_eq_left hp]
  simp only [switched,swapSide,ite_eq_right hp,map_smul,← localAd_mul,← pow_two,hi,
    localAd_one,neg_smul,map_neg]
  abel

theorem switch_bijective {n : G.Point K} (hi : n^2 = 1) (v : ι → G.lie)
    (P : ι → Prop) [DecidablePred P] {j : N.Hom G} {a b : Motion G ι}
    (ha : a.linear = combine v) (hb : b.linear = combine (switched n v P))
    (ht : Function.Bijective (joined a j n)) : Function.Bijective (joined b j n) := by
  have he : (joined b j n : ((ι → K) × N.lie × (ι → K)) → G.lie) =
      (joined a j n) ∘ turn N P := by
    funext z
    change b.linear z.1 + j.tangent z.2.1 - localAd n (b.linear z.2.2) =
      a.linear (swapSide P z.1 z.2.2) + j.tangent z.2.1 -
        localAd n (a.linear (swapSide P z.2.2 z.1))
    rw [ha,hb,add_sub_right_comm,switch_eq hi,add_sub_right_comm]
  rw [he]
  exact ht.comp (turn_twice N P).bijective

end
end PhaseTwo.Chart
