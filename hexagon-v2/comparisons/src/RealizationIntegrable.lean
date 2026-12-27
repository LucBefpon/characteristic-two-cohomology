import RealizationCyclic

/-! # Integrability of the word model for dominant integral generators -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Type} {L : Type} [Field L]
  {μ : J → F.P} {x : Words d J L} {a : F.P}

theorem killed_seed (i : Node d) {k : J} (h : d.Dominant (μ k)) :
    Killed (down (L := L) μ i) (seed k) := by
  let n := (Lattice.pair (μ k) (d.coroot i.val)).toNat
  have hn : (n : L) = Lattice.pair (μ k) (d.coroot i.val) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (h _ (nodeRoot i))]
  refine ⟨n+1,zero_of_up (fun j => ?_) (fun l => ?_)⟩
  · by_cases he : j = i
    · subst j
      apply string_end (H := toral (d := d) μ (d.coroot i.val))
      · rw [up_down,ite_eq_left rfl]
      · exact own_down μ i
      · rw [hn];exact (seed_graded μ k).toral _
      exact seed_up _ _
    have hc : Commute (up j) (down (L := L) μ i) := by
      apply sub_eq_zero.mp
      rw [← br_eq,up_down,ite_eq_right he]
    rw [← mul_apply_eq_comp,(hc.pow_right _).eq,mul_apply_eq_comp,seed_up,map_zero]
  rw [pow_succ',mul_apply_eq_comp,down_nil]

theorem killed_cyclic (T : Module.End L (Words d J L))
    (ht : ∀ k w, Killed T (monomial μ k w)) (hx : x ∈ cyclic d μ L) : Killed T x := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨k,w⟩,rfl⟩ := h;exact ht k w
  | zero => exact killed_zero T
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.smul c

theorem killed_down [Infinite K] (hs : d.RootSupport) (hm : ∀ k, d.Dominant (μ k))
    (i : Node d) (hx : x ∈ cyclic d μ L) : Killed (down μ i) x := by
  refine killed_cyclic _ (fun k w => ?_) hx
  induction w with
  | nil => exact killed_seed i (hm k)
  | cons j w ih => exact killed_apply (adKilled μ hs i j) ih

theorem killed_up (i : Node d) (hx : x ∈ cyclic d μ L) : Killed (up i) x := by
  refine killed_cyclic _ (fun k w => ?_) hx
  induction w with
  | nil => exact ⟨1,by rw [pow_one,monomial,seed_up]⟩
  | cons j w ih =>
    refine killed_apply ?_ ih
    refine ⟨3,?_⟩
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ,mul_apply_eq_comp,up_down]
    split
    · rw [pow_two,mul_apply_eq_comp,br_skew (up (J := J) (L := L) i)
        (toral (d := d) μ (d.coroot j.val)),toral_up,
        map_neg,map_smul,br_self,smul_zero,neg_zero]
    rw [map_zero]

theorem last_power {M : Type} [AddCommGroup M] [Module L M]
    {T : Module.End L M} {v : M} (hn : v ≠ 0) (hk : Killed T v) :
    ∃ n : ℕ, (T^n) v ≠ 0 ∧ T ((T^n) v) = 0 := by
  classical
  let n := Nat.find hk
  have he : (T^n) v = 0 := Nat.find_spec hk
  have hp : n ≠ 0 := by intro hz;rw [hz,pow_zero,one_apply_eq_self] at he;exact hn he
  refine ⟨n-1,fun h => ?_,?_⟩
  · exact (not_le.mpr (show n-1 < n by omega)) (Nat.find_min' hk h)
  rw [← mul_apply_eq_comp,← pow_succ',Nat.sub_add_cancel (by omega)]
  exact he

theorem top_length [CharZero L] {M : Type} [AddCommGroup M] [Module L M]
    {E F H : Module.End L M} {v : M} {m : ℤ}
    (he : br E F = H) (hf : br H F = (-2 : L) • F)
    (hv : H v = (m : L) • v) (hz : E v = 0) (hn : v ≠ 0) (hk : Killed F v) :
    ∃ n : ℕ, m = n ∧ (F^n) v ≠ 0 := by
  obtain ⟨n,hn,h⟩ := last_power hn hk
  have hp := string_raise he hf hv hz n
  rw [pow_succ',mul_apply_eq_comp,h,map_zero,eq_comm,smul_eq_zero] at hp
  have hc : (n : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp (hp.resolve_right hn)).resolve_left hc)
  exact ⟨n,by exact_mod_cast hm,hn⟩

#print axioms killed_down
#print axioms killed_up
#print axioms top_length
end PhaseTwo.Manuscript.Forms.Construction
