import PhaseTwo.SpanAnnihilate

/-! # Converting a trace relation to a stationary local square root -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {I : Type} [Fintype I] {n : G.Point K} {v : G.lie}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem prod_derivative (v : G.lie) (r : I → A) (hr : ∀ i, G.ε (r i) = 1) :
    v.val.lin (∏ i, r i) = ∑ i, v.val.lin (r i) := by
  classical
  suffices ∀ s : Finset I, v.val.lin (∏ i ∈ s, r i) = ∑ i ∈ s, v.val.lin (r i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,((mem_lie _).mp v.property).one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,v.property _ _,hr,ih,map_prod]
    simp only [hr,Finset.prod_const_one,one_mul,add_comm]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem prod_sq (f r : I → A) (k : A) (hr : ∀ i, f i * k = r i ^2) (x : G.Point K) :
    x.eval (∏ i, r i)^2 = x.eval (∏ i, f i) * x.eval k ^ Fintype.card I := by
  rw [← map_pow,← Finset.prod_pow]
  simp_rw [← hr]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,map_mul,map_pow]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem sum_sq (f r : I → A) (k : A) (hr : ∀ i, f i * k = r i ^2) (x : G.Point K)
    (hx : ∑ i, x.eval (f i) = (Fintype.card I : K)) :
    x.eval (∑ i, r i)^2 = (Fintype.card I : K) * x.eval k := by
  rw [map_sum,square_sum]
  simp_rw [← map_pow,← hr,map_mul]
  rw [← Finset.sum_mul,hx]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rooted_of_trace (hv : v ∈ groupTangent n) (f r : I → A) (k : A) (hk : Stationary v k)
    (hf : ∀ i, G.ε (f i) = 1) (hr : ∀ i, f i*k = r i^2)
    (ht : ∀ x, IsConj n x → ∑ i, x.eval (f i) = (Fintype.card I : K)) :
    Rooted n v (∏ i, f i) := by
  have h₁ (i) : G.ε (r i) = 1 := by
    have hh := congrArg G.ε (hr i)
    rw [map_mul,hf,hk.1,one_mul,map_pow] at hh
    exact frobenius_inj K 2 (show G.ε (r i)^2 = (1 : K)^2 by rw [← hh,one_pow])
  let s := ∏ i, r i
  let l := ∑ i, r i
  have hs : G.ε s = 1 := by simp only [s,map_prod,h₁,Finset.prod_const_one]
  have hl : G.ε l = Fintype.card I := by
    simp only [l,map_sum,h₁,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hsl : v.val.lin s = v.val.lin l := by
    unfold s l
    rw [prod_derivative _ _ h₁,map_sum]
  rcases Nat.even_or_odd (Fintype.card I) with ⟨m,hm⟩|⟨m,hm⟩
  · have hz : (Fintype.card I : K) = 0 := by rw [hm,Nat.cast_add,twice K]
    have h₀ : v.val.lin l = 0 := by
      apply hv
      rintro _ ⟨g,rfl⟩
      have h := sum_sq f r k hr _ (ht _ (isConj_iff.mpr ⟨g,rfl⟩))
      rw [hz,zero_mul] at h
      exact eq_zero_of_pow_eq_zero h
    refine ⟨k^m,s,hk.pow _,⟨hs,hsl.trans h₀⟩,fun x _ => ?_⟩
    rw [show s = ∏ i, r i from rfl,prod_sq f r k hr,map_pow,hm,pow_two,pow_add]
  have hz : (Fintype.card I : K) = 1 := by
    rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,show (2 : K) = 0 from by simp,
      zero_mul,zero_add]
  rw [hz] at hl
  refine ⟨k^(m+1),s*l,hk.pow _,⟨by rw [map_mul,hs,hl,one_mul],?_⟩,fun x hx => ?_⟩
  · rw [v.property _ _,hs,hl,hsl,twice K]
  unfold s l
  rw [map_mul,mul_pow,prod_sq f r k hr,sum_sq f r k hr _ (ht _ hx),hz,one_mul,map_pow,
    mul_assoc,← pow_succ,← pow_mul,hm,show (m+1)*2 = 2*m+1+1 by omega]

end
end PhaseTwo.Span
