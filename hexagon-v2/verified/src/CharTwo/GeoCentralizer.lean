import CharTwo.GeoConjugation

/-!
# Simultaneous alignment of commuting odd torsion

The centralizer of any set of constant points over an arbitrary test
ring is cut out by equations from finitely many of the constants.
Each correction centralizes the elements already matched. After the
finite corrections, the remaining equalities follow from commutation.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}

variable {ι : Type} (t : ι → G.Point K)

/-- Equations of the centralizer, tested without taking radicals. -/
def equations (E : Finset ι) : Ideal A :=
  Ideal.span {a | ∃ i ∈ E, ∃ b, a = (conjugate (t i)).pull b - b}

theorem equations_mono {E D : Finset ι} (h : E ⊆ D) :
    equations t E ≤ equations t D := by
  apply Ideal.span_mono
  rintro a ⟨i,hi,b,hb⟩
  exact ⟨i,h hi,b,hb⟩

theorem equations_iff (E : Finset ι) (g : G.Point R) :
    equations t E ≤ RingHom.ker g.eval ↔ ∀ i ∈ E, Commute g (base R (t i)) := by
  rw [equations,Ideal.span_le]
  constructor
  · intro h i hi
    have he : (conjugate (t i)).point g = g := by
      apply Point.ext
      apply AlgHom.ext
      intro b
      have hf : g.eval ((conjugate (t i)).pull b - b) = 0 := h ⟨i,hi,b,rfl⟩
      rwa [map_sub,sub_eq_zero] at hf
    rw [conjugate_point,mul_assoc,inv_mul_eq_iff_eq_mul] at he
    exact he
  intro h
  rintro _ ⟨i,hi,b,rfl⟩
  change g.eval (_ - b) = 0
  rw [map_sub,← Hom.point_eval,conjugate_point,mul_assoc,(h i hi).eq,inv_mul_cancel_left,sub_self]

variable [Algebra.FiniteType K A]

theorem finite_centralizer : ∃ E : Finset ι, ∀ g : G.Point R,
    (∀ i ∈ E, Commute g (base R (t i))) → ∀ i, Commute g (base R (t i)) := by
  classical
  let := Algebra.FiniteType.isNoetherianRing K A
  let : WellFoundedGT (Ideal A) := IsNoetherian.wf inferInstance
  obtain ⟨E,_,hm⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True)
    (equations t) ⟨∅,trivial⟩
  refine ⟨E,fun g hg i => ?_⟩
  exact (equations_iff t (insert i E) g).mp
    ((hm trivial (equations_mono t (Finset.subset_insert _ _))).trans
      ((equations_iff t E g).mpr hg)) i (Finset.mem_insert_self _ _)

variable [CharP K 2] [Nontrivial R]
    (x y : ι → G.Point R)
    (hx : ∀ i j, Commute (x i) (x j)) (hy : ∀ i j, Commute (y i) (y j))
    (hn : ∀ i, ∃ n : ℕ, Odd n ∧ x i ^ n = 1 ∧ y i ^ n = 1)
    (he : ∀ i, reduce (nilradical R) (x i) = reduce (nilradical R) (y i))
include hx hy hn he

theorem finite_align (E : Finset ι) :
    ∃ g : G.Point R, reduce (nilradical R) g = 1 ∧ ∀ i ∈ E, g*x i*g⁻¹ = y i := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1,map_one _,by simp⟩
  | insert i E _ ih =>
    obtain ⟨u,hu,hE⟩ := ih
    obtain ⟨n,hodd,h1,h2⟩ := hn i
    have hi : (u*x i*u⁻¹)^n = 1 := by rw [conj_pow,h1,mul_one,mul_inv_cancel]
    have hf : reduce (nilradical R) (u*x i*u⁻¹) = reduce (nilradical R) (y i) := by
      rw [map_mul,map_mul,map_inv,hu,inv_one,one_mul,mul_one,he]
    obtain ⟨v,hv,hv',hc⟩ := conjugate_cyclic hodd hi h2 hf
    refine ⟨v*u,by rw [map_mul,hv,hu,one_mul],fun j hj => ?_⟩
    rw [mul_inv_rev,← mul_assoc,mul_assoc v u,mul_assoc v (u*x j)]
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact hv'
    have hw : Commute (y j) (u*x i*u⁻¹) := by
      rw [← hE j hj']
      exact (hx j i).map (MulAut.conj u).toMonoidHom
    rw [hE _ hj',(hc _ hw (hy j i)).symm.eq,mul_inv_cancel_right]

omit hy hn he in
theorem align (ht : ∀ i j, Commute (t i) (t j))
    (hn' : ∀ i, ∃ n : ℕ, Odd n ∧ x i ^ n = 1 ∧ t i ^ n = 1)
    (he' : ∀ i, reduce (nilradical R) (x i) = reduce (nilradical R) (base R (t i))) :
    ∃ g : G.Point R, reduce (nilradical R) g = 1 ∧ ∀ i, g*x i*g⁻¹ = base R (t i) := by
  obtain ⟨E,hE⟩ := finite_centralizer (R := R) t
  have hu (i j) : Commute (base R (t i)) (base R (t j)) :=
    (ht i j).map (Point.extend (Algebra.ofId K R))
  have hp (i) : ∃ n : ℕ, Odd n ∧ x i ^ n = 1 ∧ base R (t i) ^ n = 1 := by
    obtain ⟨n,ho,h₁,h₂⟩ := hn' i
    exact ⟨n,ho,h₁,by rw [base,← map_pow,h₂,map_one]⟩
  obtain ⟨g,hg,hg'⟩ := finite_align x (fun i => base R (t i)) hx hu hp he' E
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨n,ho,h₁,h₂⟩ := hp i
  apply commute_odd ho (by rw [conj_pow,h₁,mul_one,mul_inv_cancel]) h₂
  · rw [map_mul,map_mul,map_inv,hg,inv_one,one_mul,mul_one,he']
  apply hE _ _ i
  intro j hj
  rw [← hg' j hj]
  exact (hx i j).map (MulAut.conj g)

end
end CharTwo.Geometric
