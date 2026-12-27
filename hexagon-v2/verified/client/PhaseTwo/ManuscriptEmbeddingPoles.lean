import PhaseTwo.ManuscriptEmbeddingDivisor

/-!
# The codimension-one intersection property

A fraction with maximal proper denominator ideal has prime denominator.
If a smaller nonzero prime existed, multiplication by the fraction would
preserve a nonzero finite module, contradicting normality.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {T : Subalgebra K E} {x y : E}

def denominators (T : Subalgebra K E) (x : E) : Ideal T where
  carrier := {a | (a : E)*x ∈ T}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ((a : E) + b)*x ∈ T
    rw [add_mul];exact T.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change ((a : E)*b)*x ∈ T
    rw [mul_assoc]; exact T.mul_mem a.property hb

theorem more_denominators (x : E) (a : T) :
    denominators T x ≤ denominators T (a*x) := by
  intro b hb
  change (b : E)*((a : E)*x) ∈ T
  rw [mul_left_comm]
  exact T.mul_mem a.property hb

variable [IsNoetherianRing T]

theorem maximal_denom (hx : x ∉ T) :
    ∃ y : E, y ∉ T ∧ denominators T x ≤ denominators T y ∧ (denominators T y).IsPrime := by
  obtain ⟨a,ha,hm⟩ := exists_maximalFor_of_wellFoundedGT
    (fun a : T => (a : E)*x ∉ T) (fun a => denominators T ((a : E)*x)) ⟨1,by simpa⟩
  let y := (a : E)*x
  refine ⟨y,ha,more_denominators x a,?_,?_⟩
  · intro ht
    have h₁ := (denominators T y).eq_top_iff_one.mp ht
    change (1 : E)*y ∈ T at h₁
    rw [one_mul] at h₁
    exact ha h₁
  intro b c h
  by_cases hc : c ∈ denominators T y
  · exact .inr hc
  have he : ((c*a : T) : E)*x = (c : E)*y := mul_assoc _ _ _
  have hle : denominators T y ≤ denominators T (((c*a : T) : E)*x) := by
    rw [he];exact more_denominators y c
  left
  refine hm (show ((c*a : T) : E)*x ∉ T by rw [he];exact hc) hle ?_
  change b ∈ denominators T (((c*a : T) : E)*x)
  rw [he]
  change (b : E)*((c : E)*y) ∈ T
  rw [←mul_assoc];exact h

variable [IsFractionRing T E] [IsIntegrallyClosed T]

theorem integral_mem {T : Subalgebra K E} [IsFractionRing T E] [IsIntegrallyClosed T]
    {y : E} (hy : IsIntegral T y) : y ∈ T := by
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff E).mp ‹IsIntegrallyClosed T› hy
  exact ha ▸ a.property

theorem preserves_prime {Q : Ideal T} (hq : Q.IsPrime) (hq' : Q ≠ ⊥)
    (hy : y ∉ T) (hle : Q ≤ denominators T y) : denominators T y ≤ Q := by
  by_contra hn
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp (show ¬(denominators T y : Set T) ⊆ Q from hn)
  let N := Submodule.map (Algebra.linearMap T E) Q
  have hg : N.FG := Submodule.FG.map _ (Ideal.fg_of_isNoetherianRing Q)
  have hn' : N ≠ ⊥ := by
    intro he
    apply hq'
    refine Q.eq_bot_iff.mpr fun a ha => ?_
    exact Subtype.ext (show (a : E) = 0 from N.eq_bot_iff.mp he _ ⟨a,ha,rfl⟩)
  apply hy
  apply integral_mem
  refine isIntegral_of_smul_mem_submodule N hn' hg y ?_
  rintro _ ⟨a,ha,rfl⟩
  let u : T := ⟨(a : E)*y,hle ha⟩
  let v : T := ⟨(b : E)*y,hb⟩
  have he : b*u = a*v := Subtype.ext (mul_left_comm _ _ _)
  have hu := (hq.mem_or_mem (show b*u ∈ Q from he.symm ▸ Q.mul_mem_right v ha)).resolve_left hb'
  exact ⟨u,hu,mul_comm _ _⟩

theorem poles (hx : x ∉ T) : ∃ P : Ideal T, Divisor P ∧ denominators T x ≤ P := by
  obtain ⟨y,hy,h,hh⟩ := maximal_denom hx
  refine ⟨_,⟨hh,?_,fun _ hq hq' => preserves_prime hq hq' hy⟩,h⟩
  obtain ⟨a,b,hb,he⟩ := Jacobson.clear_square T y
  intro h₀
  apply pow_ne_zero 2 hb
  apply (denominators T y).eq_bot_iff.mp h₀
  change algebraMap T E (b^2)*y ∈ T
  rw [mul_comm,he]
  exact a.property

theorem no_poles (h : ∀ P : Ideal T, Divisor P → ∃ a : T, a ∉ P ∧ (a : E)*x ∈ T) :
    x ∈ T := by
  by_contra hn
  obtain ⟨P,hp,hle⟩ := poles hn
  obtain ⟨a,ha,ha'⟩ := h P hp
  exact ha (hle ha')

end
end PhaseTwo.ManuscriptEmbedding
