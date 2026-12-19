import CharTwo.MiddleProduct

/-!
# Pure leading terms on the two-sided cell

The auxiliary height has a central absolute-value term. Multiplication
of leading terms is used only where this height is additive. This
includes each ray and all shifts by a self-dual weight.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (d' : F.Data)

theorem proper_nsmul (n : ℕ) (a : F.P) :
    d'.properHeight (n • a) = (n:ℤ) * d'.properHeight a := by
  unfold properHeight centralSize height
  simp only [← natCast_zsmul,smul_pair,abs_mul,abs_of_nonneg (Int.natCast_nonneg n),
    Finset.mul_sum,mul_add]

theorem proper_ray (n m : ℕ) (a : F.P) :
    d'.properHeight (n • a + m • a) = d'.properHeight (n • a) + d'.properHeight (m • a) := by
  rw [← add_smul,proper_nsmul,proper_nsmul,proper_nsmul,Nat.cast_add,add_mul]

theorem Expansion.proper_shift (e : d.Expansion) {a : F.P} (ha : a ∈ d.Γ) (b : F.P) :
    d.properHeight (a+b) = d.properHeight a + d.properHeight b := by
  rw [e.proper_self ha,properHeight,properHeight,height_add,add_assoc]
  simp only [centralSize,add_pair,e.central_zero ha,zero_add]

theorem Expansion.proper_shift_right (e : d.Expansion) (a : F.P) {b : F.P} (hb : b ∈ d.Γ) :
    d.properHeight (a+b) = d.properHeight a + d.properHeight b := by
  rw [add_comm a b,e.proper_shift hb,add_comm]

namespace SectionData
variable (q : d.SectionData) {a b c : F.P} {f g x y z w : A} {u v : G.Point K}

structure Lead (a : F.P) (f x y : A) : Prop where
  top : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = G.regular x u⁻¹ * G.regular y v⁻¹
  off : ∀ u ∈ F.U, ∀ v ∈ F.U, ∀ b, d.properHeight a ≤ d.properHeight b → b ≠ a →
    q.middle b f u v = 0

def Lifts (a : F.P) (x y : A) : Prop := ∃ f : A, q.Lead a f x y

variable {q}

theorem Lead.strict (hx : q.Lead a f x y) (hu : u ∈ F.U) (hv : v ∈ F.U)
    (hn : q.middle b f u v ≠ 0) : d.properHeight b < d.properHeight a ∨ b = a := by
  by_cases h : b = a
  · exact .inr h
  exact .inl (lt_of_not_ge (fun hm => hn (hx.off _ hu _ hv _ hm h)))

theorem Lead.pair (hx : q.Lead a f x y) (hy : q.Lead b g z w)
    (h : d.properHeight (a+b) = d.properHeight a + d.properHeight b)
    (hu : u ∈ F.U) (hv : v ∈ F.U) {i j : F.P}
    (hl : d.properHeight (a+b) ≤ d.properHeight (i+j))
    (hn : q.middle i f u v * q.middle j g u v ≠ 0) : i = a ∧ j = b := by
  obtain ⟨hn₁,hn₂⟩ := mul_ne_zero_iff.mp hn
  have hp := d.proper_subadd i j
  rcases hx.strict hu hv hn₁ with hi|rfl <;>
    rcases hy.strict hu hv hn₂ with hj|rfl <;> first | exact ⟨rfl,rfl⟩ | omega

theorem Lead.mul (hx : q.Lead a f x y) (hy : q.Lead b g z w)
    (h : d.properHeight (a+b) = d.properHeight a + d.properHeight b) :
    q.Lead (a+b) (f*g) (x*z) (y*w) := by
  constructor
  · intro u hu v hv
    rw [q.middle_mul_of (a := a) (b := b) rfl,hx.top _ hu _ hv,hy.top _ hu _ hv,map_mul,map_mul,
      Pi.mul_apply,Pi.mul_apply,mul_mul_mul_comm]
    intro i j he hn
    by_contra nz
    obtain ⟨hi,hj⟩ := hx.pair hy h hu hv (congrArg d.properHeight he).le nz
    exact hn.elim (· hi) (· hj)
  intro u hu v hv c hc hn
  apply q.middle_mul_zero
  intro i j he
  subst c
  exact by_contra fun nz => hn (congrArg₂ (·+·) (hx.pair hy h hu hv hc nz).1
    (hx.pair hy h hu hv hc nz).2)

theorem Lifts.mul (hx : q.Lifts a x y) (hy : q.Lifts b z w)
    (h : d.properHeight (a+b) = d.properHeight a + d.properHeight b) :
    q.Lifts (a+b) (x*z) (y*w) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  exact ⟨_,hf.mul hg h⟩

theorem Lifts.congr (hx : q.Lifts a x y)
    (hl : ∀ u ∈ F.U, G.regular x u = G.regular z u)
    (hr : ∀ v ∈ F.U, G.regular y v = G.regular w v) : q.Lifts a z w := by
  obtain ⟨f,hf⟩ := hx
  exact ⟨f,fun u hu v hv => by
    rw [hf.top u hu v hv,hl _ (unipotents_inv hu),hr _ (unipotents_inv hv)],hf.off⟩

theorem Lifts.add (hx : q.Lifts a x y) (hz : q.Lifts a z y) : q.Lifts a (x+z) y := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hz
  refine ⟨f+g,fun u hu v hv => ?_,fun u hu v hv b hb hn => ?_⟩
  · rw [middle_add,hf.top _ hu _ hv,hg.top _ hu _ hv,map_add,Pi.add_apply,add_mul]
  rw [middle_add,hf.off _ hu _ hv _ hb hn,hg.off _ hu _ hv _ hb hn,zero_add]

theorem Lifts.smul (hx : q.Lifts a x y) (k : K) : q.Lifts a (k • x) y := by
  obtain ⟨f,hf⟩ := hx
  refine ⟨k • f,fun u hu v hv => ?_,fun u hu v hv b hb hn => ?_⟩
  · rw [middle_smul,hf.top _ hu _ hv,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [middle_smul,hf.off _ hu _ hv _ hb hn,mul_zero]

theorem Lifts.zero (q : d.SectionData) (a : F.P) (y : A) : q.Lifts a 0 y :=
  ⟨0,fun u _ v _ => by rw [middle_zero,map_zero,Pi.zero_apply,zero_mul],
    fun u _ v _ b _ _ => q.middle_zero _ _ _⟩

theorem Lifts.zero_right (q : d.SectionData) (a : F.P) (x : A) : q.Lifts a x 0 :=
  ⟨0,fun u _ v _ => by rw [middle_zero,map_zero,Pi.zero_apply,mul_zero],
    fun u _ v _ b _ _ => q.middle_zero _ _ _⟩

theorem Lifts.one (q : d.SectionData) : q.Lifts 0 1 1 := by
  have hw : (1:A) ∈ d.weights.eig G.regularL 0 := by
    rintro _ ⟨t,rfl⟩
    change Arc.leftPull _ 1 = F.T.χ _ _ • (1:A)
    rw [map_one,F.T.χ_apply,character_zero,Units.val_one,one_smul]
  refine ⟨1,fun u _ v _ => ?_,fun u _ v _ b _ hn => ?_⟩
  · rw [middle,regularL_apply,map_one,d.regular_split.proj_same hw,map_one]
    exact (one_mul (1:K)).symm
  rw [middle,regularL_apply,map_one,d.regular_split.proj_other hn hw,map_zero]
  rfl

theorem Lifts.pow (hx : q.Lifts a x y) (n : ℕ) : q.Lifts (n • a) (x^n) (y^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero,pow_zero]; exact one q
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact ih.mul hx (by simpa only [one_smul] using d.proper_ray n 1 a)

theorem Lifts.swap (hx : q.Lifts a x y) : q.Lifts (-d.w₀ a) y x := by
  obtain ⟨f,hf⟩ := hx
  refine ⟨G.σ f,fun u hu v hv => ?_,fun u hu v hv b hb hn => ?_⟩
  · rw [middle_inv,map_neg,q.representative.involution,neg_neg,hf.top v hv u hu,mul_comm]
  rw [middle_inv]
  apply hf.off _ hv _ hu
  · rw [q.expansion.proper_star (q.opposes.reverses q.representative)]
    rwa [q.expansion.proper_star (q.opposes.reverses q.representative)] at hb
  intro he
  apply hn
  rw [← he,map_neg,q.representative.involution,neg_neg]

end SectionData
end
end CharTwo.AffineGroup.Flag.Data
