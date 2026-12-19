import CharTwo.VertexDualityBoundaries

/-!
# Concentration after imposing one more regular relation

A preferred generator identifies cohomology with the old quotient of T.
Regularity rules out a kernel on this class module. The next cohomology
is its cokernel under multiplication by the new relation.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}

structure Top (q : ι → T) (S : Finset ι) (z : Hom K P T (n+1)) : Prop where
  closed : Closed q S z
  onto : ∀ x : Hom K P T (n+1), Closed q S x → ∃ t, Boundary q S (x - act t z)
  kernel : ∀ t, Boundary q S (act t z) ↔ t ∈ ideal q S
  other : ∀ k, k ≠ n → ∀ x : Hom K P T (k+1), Closed q S x → Boundary q S x

namespace Top
variable [DecidableEq ι] {z y : Hom K P T (n+1)}
    (M : Top q S z) (hr : Regular q) (hi : i ∉ S)
include M

omit [DecidableEq ι] in
theorem killed (t : T) (ht : Boundary q S (act (q i) (act t z))) (h : Regular q)
    (e : i ∉ S) : Boundary q S (act t z) := by
  rw [act_mul] at ht
  exact (M.kernel _).mpr (h S i e _ ((M.kernel _).mp ht))

include hr hi in
theorem old {k : ℕ} {x : Hom K P T (k+1)} (hx : Closed q (insert i S) x) :
    Boundary q S x := by
  have ha : Closed q S x := ⟨hx.1.old,hx.2⟩
  by_cases e : k = n
  · subst k
    obtain ⟨t,ht⟩ := M.onto x ha
    have hv := ht.acted (q i)
    rw [act_sub_right,hx.1.new] at hv
    have ht' : Boundary q S (act (q i) (act t z)) := by
      have h := (boundary_zero (K := K) (P := P) (q := q) (S := S) (n := n)).sub hv
      rwa [zero_sub,zero_sub,neg_neg] at h
    have h := ht.sub ((boundary_zero (K := K) (P := P) (q := q) (S := S) (n := n)).sub
      (M.killed t ht' hr hi))
    rwa [sub_sub_sub_cancel_right,sub_zero] at h
  exact M.other _ e x ha

variable [CharP K 2]

include hr hi in
theorem other_next (k : ℕ) (hk : k ≠ n+1) (x : Hom K P T (k+1))
    (hx : Closed q (insert i S) x) : Boundary q (insert i S) x := by
  have he := M.old hr hi hx
  cases k with
  | zero => exact boundary_initial.mpr (boundary_initial.mp he)
  | succ k =>
    obtain ⟨b,_,hb,rfl⟩ := he
    exact hr.connect hi hb (M.other k (fun e => hk (congrArg Nat.succ e)) _
      ⟨hb.acted _,by rw [←act_diff,hx.1.new]⟩)

include hr hi in
theorem onto_next (hy : Kills q S y) (he : act (q i) y = z)
    (x : Hom K P T (n+2)) (hx : Closed q (insert i S) x) :
    ∃ t, Boundary q (insert i S) (x - act t (homD K P T (n+1) y)) := by
  obtain ⟨b,_,hb,rfl⟩ := M.old hr hi hx
  obtain ⟨t,ht⟩ := M.onto (act (q i) b) ⟨hb.acted _,by rw [←act_diff,hx.1.new]⟩
  refine ⟨t,?_⟩
  rw [act_diff,←map_sub]
  apply hr.connect hi (hb.sub (hy.acted t))
  rw [act_sub_right,act_mul,mul_comm,←act_mul,he]
  exact ht

omit [CharP K 2] in
theorem kernel_next (he : act (q i) y = z) (hy : Kills q S y) (t : T)
    (ht : Boundary q (insert i S) (act t (homD K P T (n+1) y))) :
    t ∈ ideal q (insert i S) := by
  obtain ⟨b,_,hb,hb'⟩ := ht
  have hc : Closed q S (act t y - b) :=
    ⟨(hy.acted t).sub hb.old,by rw [map_sub,hb',act_diff,sub_self]⟩
  obtain ⟨u,hu⟩ := M.onto _ hc
  have h := hu.acted (q i)
  rw [act_sub_right,act_sub_right,hb.new,sub_zero,act_mul,mul_comm (q i) t,
    ←act_mul,he,act_mul,←act_sub] at h
  exact ideal_insert.mpr ⟨u,(M.kernel _).mp h⟩

include hr hi in
theorem advance (hy : Kills q S y) (he : act (q i) y = z) :
    Top q (insert i S) (homD K P T (n+1) y) where
  closed := connected_cycle M.closed hy he
  onto := M.onto_next hr hi hy he
  kernel t := ⟨M.kernel_next he hy t,fun ht => by
    rw [(connected_cycle M.closed hy he).1.ideal_zero ht]
    exact boundary_zero⟩
  other := M.other_next hr hi

end Top
end
end CharTwo.Canonical.Ambient
