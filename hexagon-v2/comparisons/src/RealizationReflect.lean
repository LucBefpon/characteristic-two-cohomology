import RealizationIntegrable

/-! # Reflection of weights on an integrable operator string -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L M : Type} [Field L] [CharZero L] [AddCommGroup M] [Module L M]
  {E F H : Module.End L M} {v : M} {m : ℤ} {P : ℤ → M → Prop}

theorem string_positive (hm : 0 ≤ m)
    (he : br E F = H) (hf : br H F = (-2 : L) • F)
    (hE : ∀ n x, P n x → P (n+1) (E x)) (hF : ∀ n x, P n x → P (n-1) (F x))
    (hH : ∀ n x, P n x → H x = ((m+2*n : ℤ) : L) • x)
    (hk : ∀ n x, P n x → Killed E x ∧ Killed F x)
    (hv : P 0 v) (hn : v ≠ 0) : ∃ w, P (-m) w ∧ w ≠ 0 := by
  obtain ⟨k,hk',hz⟩ := last_power hn (hk 0 _ hv).1
  have hp : P k ((E^k) v) := by
    clear hk' hz
    induction k with
    | zero => simpa only [Nat.cast_zero,pow_zero,one_apply_eq_self] using hv
    | succ i ih => rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ];exact hE _ _ ih
  obtain ⟨n,hmn,hne⟩ := top_length he hf (hH _ _ hp) hz hk' (hk _ _ hp).2
  let r := n-k
  have hr : (k:ℤ) - r = -m := by unfold r;omega
  refine ⟨(F^r) ((E^k) v),?_,?_⟩
  · have aux (p : ℕ) : P ((k:ℤ)-p) ((F^p) ((E^k) v)) := by
      induction p with
      | zero => simpa only [Nat.cast_zero,sub_zero,pow_zero,one_apply_eq_self] using hp
      | succ i ih => rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,← sub_sub];exact hF _ _ ih
    rw [← hr]
    exact aux r
  intro h
  apply hne
  rw [show n = k+r by unfold r;omega,pow_add,mul_apply_eq_comp,h,map_zero]

theorem string_reflect (he : br E F = H) (hf : br H F = (-2 : L) • F)
    (he' : br H E = (2 : L) • E)
    (hE : ∀ n x, P n x → P (n+1) (E x)) (hF : ∀ n x, P n x → P (n-1) (F x))
    (hH : ∀ n x, P n x → H x = ((m+2*n : ℤ) : L) • x)
    (hk : ∀ n x, P n x → Killed E x ∧ Killed F x)
    (hv : P 0 v) (hn : v ≠ 0) : ∃ w, P (-m) w ∧ w ≠ 0 := by
  rcases le_total 0 m with h|h
  · exact string_positive h he hf hE hF hH hk hv hn
  have hb : br F E = -H := by rw [br_skew,he]
  have hb' : br (-H) E = (-2 : L) • E := by rw [br_skew,map_neg,br_skew E H,neg_neg,he',neg_smul]
  have hu := string_positive (P := fun n => P (-n)) (neg_nonneg.mpr h) hb hb'
    (fun n x hx => by rw [neg_add,← sub_eq_add_neg];exact hF _ _ hx)
    (fun n x hx => by rw [neg_sub,sub_eq_neg_add];exact hE _ _ hx)
    (fun n x hx => by
      rw [LinearMap.neg_apply,hH _ _ hx,← neg_smul,← Int.cast_neg,
        show -(m + 2 * -n) = -m + 2*n by omega])
    (fun n x hx => (hk _ _ hx).symm) (v := v) (by rw [neg_zero];exact hv) hn
  simpa only [neg_neg] using hu

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {D : G.Flag} {d : D.Data} {J : Type} {μ : J → D.P} {a : D.P}

def Occurs (d : D.Data) (μ : J → D.P) (L : Type) [Field L] (a : D.P) : Prop :=
  ∃ x : Words d J L, x ∈ cyclic d μ L ∧ Graded μ a x ∧ x ≠ 0

theorem Occurs.reflect [Infinite K] (hs : d.RootSupport) (hm : ∀ k, d.Dominant (μ k))
    (i : Node d) (h : Occurs d μ L a) : Occurs d μ L (d.rootReflection i.val a) := by
  obtain ⟨x,hx,hg,hn⟩ := h
  let P (n : ℤ) (y : Words d J L) := y ∈ cyclic d μ L ∧ Graded μ (a + n • i.val) y
  have he : br (up i) (down (L := L) μ i) = toral (d := d) μ (d.coroot i.val) := by
    rw [up_down,ite_eq_left rfl]
  have hu : br (toral (d := d) μ (d.coroot i.val)) (up i) =
      (2 : L) • (up i : Module.End L (Words d J L)) := by
    rw [toral_up,(d.reflection _ (nodeRoot i)).1,Int.cast_ofNat]
  obtain ⟨y,⟨hy,hy'⟩,hn'⟩ := string_reflect (P := P) (m := Lattice.pair a (d.coroot i.val))
    he (own_down μ i) hu
    (fun n v hv => ⟨cyclic_up i hv.1,by rw [add_smul,one_smul,← add_assoc];exact hv.2.up i⟩)
    (fun n v hv => ⟨cyclic_down i hv.1,by rw [sub_smul,one_smul,← add_sub_assoc];exact hv.2.down i⟩)
    (fun n v hv => by rw [hv.2.toral,add_pair,smul_pair,(d.reflection _ (nodeRoot i)).1,mul_comm n])
    (fun n v hv => ⟨killed_up i hv.1,killed_down hs hm i hv.1⟩) (v := x)
    ⟨hx,by rw [zero_smul,add_zero];exact hg⟩ hn
  rw [neg_smul,← sub_eq_add_neg,← d.reflection_apply] at hy'
  exact ⟨y,hy,hy',hn'⟩

#print axioms string_reflect
#print axioms Occurs.reflect
end PhaseTwo.Manuscript.Forms.Construction
