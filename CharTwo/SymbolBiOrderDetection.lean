import CharTwo.SymbolBiOrderRows

/-! # Detecting the highest character in a nonzero height row -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction B}

section
variable [Infinite K] {a b : F.P}

/-- Left translation by a torus element, evaluated at the identity, uses
the inducing character (with the opposite Borel convention). -/
theorem section_at_identity {f : d.nabla b} (ha : f ∈ d.weights.eig
    (inducedAct d.weights b) a) (hn : f.val 1 ≠ 0) : a = b := by
  by_contra h
  obtain ⟨t,ht,he⟩ := d.weights.separate h
  have hm := congrArg (fun z : d.nabla b => z.val 1)
    ((d.weights.mem_eig _).mp ha t ht)
  have ht' := f.property.2.2 1 t ht
  change f.val (t⁻¹*1) = d.weights.χ a t * f.val 1 at hm
  rw [mul_one] at hm
  rw [one_mul] at ht'
  exact he (mul_right_cancel₀ hn (hm.symm.trans ht'))

namespace HeightIso
variable (e : d.HeightIso X)

def readAt (m : ℤ) (i : d.Λ) : d.W X.rep m →ₗ[K] d.nabla i.val :=
  (DirectSum.component K _ d.cartanFamily.coefficient i).comp
    ((e.sectionsAt m).comp ((d.heightFiltration X).stepClass m))

theorem readAt_apply (m : ℤ) (i : d.Λ) (x : d.W X.rep m) :
    e.readAt m i x = e.direct (d.heightTerm X m x.val x.property) i := rfl

theorem readAt_action (m : ℤ) (i : d.Λ) (x : d.W X.rep m) (g : G.Point K) :
    e.readAt m i ⟨X.act g x.val,d.W_act X x.property g⟩ =
      inducedAct d.weights i.val g (e.readAt m i x) :=
  Subtype.ext (funext fun y => e.direct_action m x.val x.property g i y)

theorem readAt_eigen {m : ℤ} {x : d.W X.rep m} (hx : x.val ∈ d.weight X.rep a)
    (i : d.Λ) : e.readAt m i x ∈ d.weights.eig (inducedAct d.weights i.val) a := by
  intro t ht
  rw [← e.readAt_action,← map_smul]
  apply congrArg (e.readAt m i)
  apply Subtype.ext
  exact (X.act_rep _ _).symm.trans ((d.weights.mem_eig _).mp hx t ht)

theorem readAt_height {m : ℤ} {x : d.W X.rep m} {i : d.Λ}
    (hn : e.readAt m i x ≠ 0) : d.height i.val = m := by
  by_contra h
  exact hn ((e.direct_height_iff _ _).mpr
    ((d.heightFiltration X).stepTerm_mem m x) i h)

theorem readAt_nonzero (m : ℤ) (x : d.W X.rep m) (hx : x.val ∉ d.W X.rep (m-1)) :
    ∃ i : d.Λ, e.readAt m i x ≠ 0 := by
  by_contra! h
  apply hx
  apply ((d.heightFiltration X).stepClass_zero_iff x).mp
  apply e.sectionsAt_injective m
  rw [map_zero]
  exact DirectSum.ext fun i => h i

include e in
theorem exists_height {x : B} (hn : x ≠ 0) :
    ∃ m : ℤ, x ∈ d.W X.rep m ∧ x ∉ d.W X.rep (m-1) := by
  classical
  have h : ∃ n : ℕ, x ∈ d.W X.rep n := by
    obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
    exact ⟨m.toNat,d.W_mono X.rep (by omega : m ≤ m.toNat) hm⟩
  refine ⟨Nat.find h,Nat.find_spec h,fun hm => ?_⟩
  by_cases hz : (Nat.find h : ℤ)-1 < 0
  · rw [e.W_negative hz] at hm
    exact hn ((Submodule.mem_bot K).mp hm)
  let n := ((Nat.find h : ℤ)-1).toNat
  have he : x ∈ d.W X.rep n := by
    dsimp only [n]
    rwa [Int.toNat_of_nonneg (by omega)]
  have := Nat.find_min' h he
  unfold n at this
  omega

end HeightIso
end

section
variable [IsAlgClosed K]

theorem SectionData.induced_highest (p : d.SectionData) {a b : F.P} {f : d.nabla b}
    (hf : d.weights.Highest (inducedAct d.weights b) a f) (hn : f ≠ 0) : a = b := by
  apply section_at_identity hf.1
  intro he
  apply hn
  apply Subtype.ext
  apply p.on_upper f.property (Submodule.zero_mem _)
  intro u hu
  have h := congrArg (fun z : d.nabla b => z.val 1) (hf.2 u hu)
  change f.val (u⁻¹*1) = f.val 1 at h
  rw [mul_one,he] at h
  exact h

namespace HeightIso
variable (e : d.HeightIso X)

theorem highest_row (p : d.SectionData) {a : F.P} {m : ℤ} {x : d.W X.rep m}
    (hx : d.weights.Highest X.rep.onPoints a x.val) {i : d.Λ} (hn : e.readAt m i x ≠ 0) :
    a = i.val ∧ d.height a = m := by
  have hi : a = i.val := by
    apply p.induced_highest _ hn
    refine ⟨e.readAt_eigen hx.1 i,fun u hu => ?_⟩
    rw [← e.readAt_action]
    apply congrArg (e.readAt m i)
    exact Subtype.ext ((X.act_rep _ _).symm.trans (hx.2 u hu))
  exact ⟨hi,hi.symm ▸ e.readAt_height hn⟩

include e in
theorem highest_level (p : d.SectionData) {a : F.P} {x : B}
    (hx : d.weights.Highest X.rep.onPoints a x) (hn : x ≠ 0) :
    a ∈ d.Λ ∧ x ∈ d.W X.rep (d.height a) ∧ x ∉ d.W X.rep (d.height a - 1) := by
  obtain ⟨m,hm,hprev⟩ := e.exists_height hn
  obtain ⟨i,hi⟩ := e.readAt_nonzero m ⟨x,hm⟩ hprev
  obtain ⟨ha,hh⟩ := e.highest_row p hx hi
  rw [hh]
  exact ⟨ha.symm ▸ i.property,hm,hprev⟩

end HeightIso
end
end CharTwo.AffineGroup.Flag.Data
