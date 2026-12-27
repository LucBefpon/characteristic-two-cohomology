import RealizationWords

/-! # The negative Serre relations on word functions

A strictly lowering endomorphism commuting with every raising
operator vanishes. Apply the operator string computation to the
commutator action to obtain integrability on the cyclic span.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Type} {L : Type} [Field L]
  (μ : J → F.P)

theorem zero_of_up {x : Words d J L} (h : ∀ i, up i x = 0) (h0 : ∀ k, x k [] = 0) :
    x = 0 := by
  funext k w
  cases w with
  | nil => exact h0 k
  | cons j w => exact congrFun (congrFun (h j) k) w

theorem zero_of_br_up {X : Module.End L (Words d J L)}
    (h : ∀ i, br (up i) X = 0) (h0 : ∀ x k, X x k [] = 0) : X = 0 := by
  apply LinearMap.ext
  intro x
  funext k w
  induction w generalizing x with
  | nil => exact h0 x k
  | cons j w ih =>
    have he := sub_eq_zero.mp (show up j (X x) - X (up j x) = 0 from
      LinearMap.congr_fun (h j) x)
    exact (congrFun (congrFun he k) w).trans (ih _)

theorem lower_iterate (i j : Node d) (n : ℕ) (x : Words d J L) (k : J) :
    ((br (down μ i))^n) (down μ j) x k [] = 0 := by
  induction n generalizing x with
  | zero => exact down_nil μ j x k
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,br_apply,Pi.sub_apply,Pi.sub_apply,down_nil,ih,sub_zero]

theorem br_zero {M : Type} [AddCommGroup M] [Module L M] : br (0 : Module.End L M) = 0 := by
  apply LinearMap.ext
  intro X
  rw [br_eq,zero_mul,mul_zero,sub_zero,LinearMap.zero_apply]

theorem br_off (i j k : Node d) (hk : k ≠ i) (n : ℕ)
    (hn : (n : ℤ) = -Lattice.pair j.val (d.coroot i.val)) [Infinite K] :
    br (up k) (((br (down (L := L) μ i))^(n+1)) (down μ j)) = 0 := by
  have hc : Commute (br (up k)) (br (down (L := L) μ i)) := by
    apply sub_eq_zero.mp
    rw [← br_eq,br_br,up_down,ite_eq_right hk,br_zero]
  rw [← mul_apply_eq_comp,(hc.pow_right _).eq,mul_apply_eq_comp,up_down]
  split
  · rw [pow_succ,mul_apply_eq_comp,br_skew (down (L := L) μ i),toral_down,map_neg,neg_eq_zero]
    cases n with
    | zero =>
      have hz := (d.pair_zero_iff (nodeRoot j) (nodeRoot i)).mp (by omega)
      rw [hz,Int.cast_zero,neg_zero,zero_smul,map_zero]
    | succ n =>
      rw [pow_succ,mul_apply_eq_comp,map_smul,br_self,smul_zero,map_zero]
  rw [map_zero]

variable [Infinite K]

theorem lowerSerre (i j : Node d) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℤ) = -Lattice.pair j.val (d.coroot i.val)) :
    ((br (down (L := L) μ i))^(n+1)) (down μ j) = 0 := by
  refine zero_of_br_up (fun k => ?_) (lower_iterate μ i j _)
  by_cases hk : k = i
  · subst k
    apply string_end (H := br (toral (L := L) (d := d) μ (d.coroot i.val)))
    · rw [br_br,up_down,ite_eq_left rfl]
    · rw [br_br,own_down,br_smul]
    · rw [toral_down,← Int.cast_neg,← hn,Int.cast_natCast]
    rw [up_down,ite_eq_right hij]
  exact br_off μ i j k hk n hn

theorem adKilled (hs : d.RootSupport) (i j : Node d) :
    Killed (br (down (L := L) μ i)) (down μ j) := by
  by_cases h : i = j
  · subst j
    exact ⟨1,by rw [pow_one,br_self]⟩
  have hx := hs.subsystem.simple_obtuse i.property j.property
    (fun he => h (Subtype.ext he))
  exact ⟨_,lowerSerre μ i j h _ (Int.toNat_of_nonneg (neg_nonneg.mpr hx))⟩

#print axioms lowerSerre
#print axioms adKilled
end PhaseTwo.Manuscript.Forms.Construction
