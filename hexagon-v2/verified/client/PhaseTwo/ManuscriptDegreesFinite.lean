import PhaseTwo.ManuscriptDegreesSocle
import PhaseTwo.ManuscriptDegreesReflect
import Extension2C.PoincareOrbits

/-! # Equivariant reciprocity for finite quotients of the character lattice -/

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

open Polynomial Regular

def invert (M : Type) [AddCommGroup M] : Group M →+* Group M := groupMap (-AddMonoidHom.id M)

theorem invert_coeff (x : Group M) (a : M) : (invert M x).coeff a = x.coeff (-a) := by
  change Finsupp.mapDomain (fun i => -i) x.coeff a = _
  simpa only [neg_neg] using
    Finsupp.mapDomain_apply_of_injective (f := fun i : M => -i) neg_injective x.coeff (-a)

theorem invert_natural {N : Type} [AddCommGroup N] (v : M →+ N) :
    (invert N).comp (groupMap v) = (groupMap v).comp (invert M) := by
  rw [invert,invert,←group_comp,←group_comp]
  exact congrArg groupMap (show (-AddMonoidHom.id N).comp v = v.comp (-AddMonoidHom.id M) from by
    ext x; simp)

variable [Fintype M]

theorem bounded_numerator {I : Ideal B} {N : ℕ}
    (h : ∀ q a, dimension red d u I q a = dimension red d u I ((N:ℤ)-q) (-a)) :
    ∃ P : Polynomial (Group M), P.natDegree ≤ N ∧
      reflect N (P.map (invert M)) = P ∧ expand P = series red d u I := by
  let P : Polynomial (Group M) :=
    ∑ i ∈ Finset.range (N+1), Polynomial.monomial i (row red d u I i)
  have hz (i : ℕ) (hi : N < i) : row red d u I i = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    change dimension red d u I i a = 0
    rw [h,neg_dim red d u I (by omega)]
  have hp (i : ℕ) : P.coeff i = row red d u I i := by
    rw [show P = _ from rfl,Polynomial.finsetSum_coeff,Finset.sum_eq_single i,Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_left rfl]
    · exact fun j _ hj => by rw [Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
    intro hi
    rw [hz i (by rw [Finset.mem_range] at hi;omega),map_zero,coeff_zero]
  have hb : P.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hp i).trans (hz i hi)
  refine ⟨P,hb,?_,?_⟩
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [coeff_reflect,coeff_map,hp,hp]
    by_cases hi : i ≤ N
    · rw [revAt_le hi]
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro a
      rw [invert_coeff]
      change dimension red d u I (N-i : ℕ) (-a) = dimension red d u I i a
      rw [Nat.cast_sub hi,← h]
    rw [show revAt N i = i from ite_eq_right hi,hz i (by omega),map_zero]
  apply Formal.ext
  intro i
  rw [coefficient_expand,hp,series,Formal.coefficient_id]


theorem numerator_symmetric {k : ℕ} (hu : ∀ a, (2^k : ℕ) • u a = 0) :
    ∃ (e : ℕ) (P : Polynomial (Group M)), d.D ≤ e*d.D ∧ P.natDegree ≤ e*d.D-d.D ∧
      reflect (e*d.D-d.D) (P.map (invert M)) = P ∧
      expand P = (1 - (MvPowerSeries.X ())^e)^d.D *
        MvPowerSeries.map (groupMap u) (Formal.sum (d.cupChar red) id Formal.locallyFinite_id) := by
  obtain ⟨σ,hσ,r,e,hcard,hlo,hr,⟨v,hv⟩,hch,hp⟩ := parameters red d k
  have hm (i : σ) : r i ∈ part red d u e 0 :=
    ⟨hr i,by rw [hv];exact inert red d u hu _⟩
  obtain ⟨P,hb,hs,he⟩ := bounded_numerator red d u (quotient_symmetry red d u hch hm hp)
  refine ⟨e,P,hlo,hb,hs,?_⟩
  rw [he,(numerator red d u hch hm).2,hcard]
  congr 1
  apply Formal.ext
  intro i
  rw [MvPowerSeries.coeff_map,Formal.coefficient_id,grouped,series,Formal.coefficient_id]

theorem finite_reciprocity {k b : ℕ} (hu : ∀ a, (2^k : ℕ) • u a = 0)
    {p s : Polynomial (GroupRing F)} (hp : p.natDegree ≤ b) (hs : s.natDegree ≤ b)
    (hf : expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p) :
    (reflect b (p.map (invert F.P)) * s).map (groupMap u) =
    (X^d.D * p * reflect b (s.map (invert F.P))).map (groupMap u) := by
  obtain ⟨e,a,he,ha,hr,h⟩ := numerator_symmetric red d u hu
  have hm := congrArg (MvPowerSeries.map (σ := Unit) (groupMap u)) hf
  rw [map_mul,expand_map,expand_map] at hm
  have ht : s.map (groupMap u) * a = (1-X^e)^d.D * p.map (groupMap u) := by
    apply expand_injective
    rw [map_mul,h,map_mul expand,map_pow,map_sub,map_one,map_pow,expand_X,←hm]
    ring
  have hg := transfer he (CharTwo.Extension2C.PoincareOrbits.even_D_reductive G d red)
    (invert M) (p.map (groupMap u)) (s.map (groupMap u)) a
    (natDegree_map_le.trans hp) (natDegree_map_le.trans hs) ha hr ht
  simp only [Polynomial.map_mul,←reflect_map,Polynomial.map_map,Polynomial.map_pow,Polynomial.map_X,
    ←invert_natural u] at hg ⊢
  exact hg


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
