import CanonicalOrbitFractions

/-! # Connecting maps and their kernels at top degree -/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
set_option autoImplicit false

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {r : σ → R} {S : Finset σ}
    {d n m l : ℕ} {j k q : ℤ} {x a : R} {i : σ}

theorem amount_add (d m l : ℕ) : amount d (m+l) = amount d m + amount d l := by
  rw [amount,Nat.cast_add,add_mul]

theorem add_parameter_degree (h : x ∈ U.space (amount d l + j + shift d (l+m) n))
    (L : Internal U) (hr : ∀ i, r i ∈ U.space d) (i : σ) :
    r i^m*x ∈ U.space (j+shift d (l+m) (n+1)) := by
  rw [shift_add,amount_add,show j+(amount d l+amount d m+shift d (l+m) n) =
    amount d m+(amount d l+j+shift d (l+m) n) by omega]
  exact U.mul (L.power (hr i) m) h

namespace Lift
variable [IsNoetherianRing R] [IsDomain R] [CharP K 2] [DecidableEq σ]
    {M : Residues U r S d n} (B : Lift M i) (L : Internal U)
    (hr : ∀ i, r i ∈ U.space d) (h0 : r i ≠ 0)

include L hr h0

theorem compare {y : Term K R n} (hy : y ∈ terms U r S n j)
    (hx : x ∈ U.space (j+shift d m (n+1)))
    (h : r i^m • y - M.rep m x ∈ bounds U r S n (amount d m+j)) :
    δ K R n y - B.nextRep m x ∈ bounds U r (insert i S) (n+1) j := by
  obtain ⟨ht,he⟩ := B.good hx
  rw [next_apply,← map_sub]
  exact connecting (m := m) L hr h0 (Submodule.sub_mem _ hy ht) (by rw [smul_sub,he];exact h)

theorem onto {z : Term K R (n+1)} (hz : z ∈ terms U r (insert i S) (n+1) j)
    (he : δ K R (n+1) z = 0) (b : ℕ) :
    ∃ m ≥ b, ∃ x ∈ U.space (j+shift d m (n+1)),
      z-B.nextRep m x ∈ bounds U r (insert i S) (n+1) j := by
  obtain ⟨hs,l,hl⟩ := terms_insert.mp hz
  obtain ⟨y,hy,hy'⟩ := mem_bounds.mp (M.above (Nat.lt_succ_self _) hs he)
  have hc : r i^l • y ∈ terms U r S n (amount d l+j) :=
    terms_smul (L.power (hr i) l) hy rfl
  have hd : δ K R n (r i^l • y) = 0 := by rw [map_smul,hy',hl]
  obtain ⟨m,hm,x,hx,hb⟩ := M.onto hc hd (max b l)
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le ((le_max_right b l).trans hm)
  subst m
  have hx' := add_parameter_degree hx L hr i
  refine ⟨l+p,(le_max_left _ _).trans hm,_,hx',?_⟩
  rw [← hy']
  apply B.compare L hr h0 hy hx'
  have hb' := bounds_smul (L.power (hr i) p) hb (show amount d p + (amount d l+j) = amount d (l+p)+j by rw [amount_add];omega)
  have hh := M.multiply hx (L.power (hr i) p)
  rw [show (p:ℤ)*d+(amount d l+j) = amount d (l+p)+j by
    rw [amount_add];unfold amount;omega] at hh
  rw [smul_sub,← mul_smul,← pow_add,Nat.add_comm p l] at hb'
  have h := Submodule.add_mem _ hb' hh
  rwa [sub_add_sub_cancel] at h

theorem multiply (hx : x ∈ U.space (j+shift d m (n+1))) (ha : a ∈ U.space k) :
    a • B.nextRep m x - B.nextRep m (a*x) ∈ bounds U r (insert i S) (n+1) (k+j) := by
  have hm : a*x ∈ U.space (k+j+shift d m (n+1)) := by
    rw [add_assoc]
    exact U.mul ha hx
  rw [B.next_apply,← map_smul]
  apply B.compare L hr h0 (terms_smul ha (B.good hx).1 rfl) hm
  rw [smul_comm,(B.good hx).2,show amount d m+(k+j) = k+(amount d m+j) by omega]
  exact M.multiply (adjusted hx) ha

theorem kill (hx : x ∈ U.space (j+shift d m (n+1))) (h : x ∈ powerIdeal r (insert i S) m) :
    B.nextRep m x ∈ bounds U r (insert i S) (n+1) j := by
  obtain ⟨a,ha,hb⟩ := power_homogeneous L hr h hx
  rw [shift_add,show j+(amount d m+shift d m n)-amount d m = j+shift d m n by omega] at ha
  have hp : r i^m ∈ U.space (amount d m) := L.power (hr i) m
  have hmul : r i^m*a ∈ U.space (amount d m+j+shift d m n) := by
    rw [add_assoc]
    exact U.mul hp ha
  have ht := M.kill (Submodule.sub_mem _ (adjusted hx) hmul) hb
  rw [map_sub] at ht
  have hd := Submodule.sub_mem _ (M.multiply ha hp) ht
  rw [sub_sub_sub_cancel_right] at hd
  obtain ⟨hc,hc'⟩ := M.cycle ha
  have hh := B.compare L hr h0 hc hx hd
  rw [hc',zero_sub] at hh
  exact (Submodule.neg_mem_iff _).mp hh

theorem advance (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1))) :
    B.nextRep m x - B.nextRep (m+1) ((∏ a ∈ insert i S, r a)*x) ∈
      bounds U r (insert i S) (n+1) j := by
  have ht := step_mem L hr (S := insert i S) (by rw [Finset.card_insert_of_notMem hi,M.card]) hx
  rw [B.next_apply]
  apply B.compare L hr h0 (B.good hx).1 ht
  rw [pow_succ',mul_smul,(B.good hx).2,Finset.prod_insert hi,mul_assoc]
  have h₁ := bounds_smul (hr i) (M.advance (adjusted hx)) rfl
  have h₂ := M.multiply (step_mem L hr M.card (adjusted hx)) (hr i)
  have h := Submodule.add_mem _ h₁ h₂
  rw [smul_sub,sub_add_sub_cancel] at h
  have e : amount d (m+1)+j = d + (amount d m+j) := by
    simp only [amount,Nat.cast_succ,add_mul,one_mul]
    omega
  rwa [e]

omit L hr h0 [IsDomain R] [CharP K 2] [IsNoetherianRing R] in
theorem clear {t b : ℕ} (hi : i ∉ S)
    (hb : (∏ h ∈ S, r h)^b *
      (r i^t * ((∏ h ∈ S, r h)^t*x) - r i^(m+t)*a) ∈ powerIdeal r S (m+t+b)) :
    (∏ h ∈ insert i S, r h)^(t+b)*x ∈ powerIdeal r (insert i S) (m+(t+b)) := by
  rw [Finset.prod_insert hi,← Nat.add_assoc m t b]
  refine power_insert.mpr ⟨(∏ h ∈ S, r h)^b * a,?_⟩
  have h := Ideal.mul_mem_left _ (r i^b) hb
  rw [mul_sub,mul_sub] at h
  rw [mul_pow,pow_add,pow_add,pow_add (r i) (m+t)]
  convert h using 1
  congr 1 <;> ac_rfl

/- If a connected class dies in the union, subtract a primitive killed
by some power of the new parameter. The remaining closed cochain can
be represented with denominators at least that large. -/
omit h0 [IsDomain R] [CharP K 2] [IsNoetherianRing R] in
theorem detect (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1)))
    (hb : B.nextRep m x ∈ bounds U r (insert i S) (n+1) j) :
    ∃ t : ℕ, (∏ h ∈ insert i S, r h)^t*x ∈ powerIdeal r (insert i S) (m+t) := by
  obtain ⟨y,hy,he⟩ := mem_bounds.mp hb
  obtain ⟨hs,l,hl⟩ := terms_insert.mp hy
  obtain ⟨hp,hp'⟩ := B.good hx
  let z := B.pre m x - y
  have hz : z ∈ terms U r S n j := Submodule.sub_mem _ hp hs
  have hz' : δ K R n z = 0 := by unfold z; rw [map_sub,he,B.next_apply,sub_self]
  obtain ⟨u,hu,a,ha,ha'⟩ := M.onto hz hz' (max m l)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ((le_max_left _ _).trans hu)
  subst u
  have hy' : r i^(m+t) • y = 0 := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ((le_max_right _ _).trans hu)
    rw [hb,Nat.add_comm l b,pow_add,mul_smul,hl,smul_zero]
  have heq : r i^(m+t) • z = r i^t • M.rep m x := by
    unfold z
    rw [smul_sub,hy',sub_zero,Nat.add_comm m t,pow_add,mul_smul,hp']
  have ha₁ : r i^(m+t) ∈ U.space (amount d (m+t)) := L.power (hr i) _
  have ha₂ : r i^t ∈ U.space (amount d t) := L.power (hr i) _
  have h₁ := Submodule.add_mem _ (bounds_smul ha₁ ha' rfl) (M.multiply ha ha₁)
  rw [smul_sub,sub_add_sub_cancel,heq] at h₁
  obtain ⟨hu,hv⟩ := advance_many M L hr (adjusted hx) t
  have h₂ := Submodule.add_mem _ (bounds_smul ha₂ hv rfl) (M.multiply hu ha₂)
  have e : amount d t+(amount d m+j) = amount d (m+t)+j := by rw [amount_add];omega
  rw [smul_sub,sub_add_sub_cancel,e] at h₂
  have h₃ := Submodule.sub_mem _ h₁ h₂
  rw [sub_sub_sub_cancel_left,← map_sub] at h₃
  have hx' := U.mul ha₂ hu
  rw [← add_assoc _ (amount d m+j),e] at hx'
  have ha'' := U.mul ha₁ ha
  rw [← add_assoc] at ha''
  obtain ⟨b,hb⟩ := M.detect (Submodule.sub_mem _ hx' ha'') h₃
  exact ⟨t+b,clear hi hb⟩

def insertOne (M : Residues U r S d n) (B : Lift M i) (L : Internal U)
    (hr : ∀ i, r i ∈ U.space d) (h0 : r i ≠ 0) (hi : i ∉ S) :
    Residues U r (insert i S) d (n+1) where
  card := by rw [Finset.card_insert_of_notMem hi,M.card]
  rep := B.nextRep
  above := above_step L hr h0 M.above
  cycle := B.cycle
  onto := B.onto L hr h0
  kill := B.kill L hr h0
  detect := B.detect L hr hi
  multiply := B.multiply L hr h0
  advance := B.advance L hr h0 hi

end Lift

theorem residues_exist [IsNoetherianRing R] [IsDomain R] [CharP K 2] (L : Internal U)
    (hs : Vertex.Free.System K (Degree U) d r) (S : Finset σ) :
    Nonempty (Residues U r S d S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨origin U r d⟩
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have h0 : r i ≠ 0 := by
      intro he
      apply MvPolynomial.X_ne_zero (R := K) i
      exact hs.injective (by rw [MvPolynomial.aeval_X,he,map_zero])
    obtain ⟨M⟩ := ih
    obtain ⟨B⟩ := lift_exists M L hs.degree h0
    exact ⟨Lift.insertOne M B L hs.degree h0 hi⟩

end CanonicalOrbit
