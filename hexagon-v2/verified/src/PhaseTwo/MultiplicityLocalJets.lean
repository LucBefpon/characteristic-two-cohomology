import PhaseTwo.MultiplicityLocalPowers

/-!
# An étale local arrow identifies all rational jets
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

theorem JetAt.jets (h : JetAt f y) (q : ℕ) :
    ∃ e : Jets (y.comp f) q ≃ₐ[K] Jets y q,
      ∀ a, e (jet (y.comp f) q a) = jet y q (f a) := by
  let x := y.comp f
  let a := (jet y q).comp f
  have ha : (residue y q).comp a = x := rfl
  obtain ⟨g,hg,hg'⟩ := factor_jet ha (residue_power y q)
  obtain ⟨b,⟨hb,hbf⟩,_⟩ := h _ (residue x q) (residue_nil x q) (jet x q) rfl
  obtain ⟨t,ht,_⟩ := factor_jet hb (residue_power x q)
  have hg₁ (u : R) : g (jet x q u) = jet y q (f u) := DFunLike.congr_fun hg u
  have ht₁ (v : B) : t (jet y q v) = b v := DFunLike.congr_fun ht v
  have hi : Function.LeftInverse t g := by
    intro z
    obtain ⟨u,rfl⟩ := jet_surj x q z
    rw [hg₁,ht₁]
    exact DFunLike.congr_fun hbf u
  have hr : Function.RightInverse t g := by
    have hu : g.comp b = jet y q := by
      obtain ⟨u,_,hu⟩ := h _ (residue y q) (residue_nil y q) a ha
      apply Eq.trans _ (hu (jet y q) ⟨rfl,rfl⟩).symm
      apply hu
      constructor
      · rw [← AlgHom.comp_assoc,hg',hb]
      rw [AlgHom.comp_assoc,hbf,hg]
    intro z
    obtain ⟨v,rfl⟩ := jet_surj y q z
    rw [ht₁]
    exact DFunLike.congr_fun hu v
  exact ⟨AlgEquiv.ofBijective g ⟨hi.injective,hr.surjective⟩,hg₁⟩

theorem JetAt.power_iff (h : JetAt f y) (q : ℕ) (a : R) :
    f a ∈ (RingHom.ker y)^q ↔ a ∈ (RingHom.ker (y.comp f))^q := by
  cases q with
  | zero => simp
  | succ q =>
    obtain ⟨e,he⟩ := h.jets q
    rw [← jet_eq_zero,← jet_eq_zero,← he,map_eq_zero_iff _ e.injective]

theorem JetAt.approximate (h : JetAt f y) (q : ℕ) (b : B) :
    ∃ a, f a - b ∈ (RingHom.ker y)^(q+1) := by
  obtain ⟨e,he⟩ := h.jets q
  obtain ⟨z,hz⟩ := e.surjective (jet y q b)
  obtain ⟨a,rfl⟩ := jet_surj (y.comp f) q z
  exact ⟨a,(jet_eq y q _ _).mp ((he a).symm.trans hz)⟩

theorem JetAt.of_equiv (e : R ≃ₐ[K] B) (y : B →ₐ[K] K) : JetAt e.toAlgHom y := by
  intro D _ _ z _ a ha
  refine ⟨a.comp e.symm.toAlgHom,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro b
    change (z.comp a) (e.symm b) = _
    rw [ha,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
  · apply AlgHom.ext
    intro r
    change a (e.symm (e r)) = _
    rw [AlgEquiv.symm_apply_apply]
  rintro b ⟨_,hb⟩
  apply AlgHom.ext
  intro c
  change b c = a (e.symm c)
  rw [← hb,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]

theorem JetAt.comp {C : Type} [CommRing C] [Algebra K C]
    {g : B →ₐ[K] C} {z : C →ₐ[K] K} (h : JetAt g z) (h' : JetAt f (z.comp g)) :
    JetAt (g.comp f) z := by
  intro D _ _ u hu a ha
  obtain ⟨b,⟨hb,hb'⟩,vb⟩ := h' _ u hu a ha
  obtain ⟨c,⟨hc,hc'⟩,vc⟩ := h _ u hu b hb
  refine ⟨c,⟨hc,?_⟩,?_⟩
  · rw [← AlgHom.comp_assoc,hc',hb']
  rintro c' ⟨hc₁,hc₂⟩
  apply vc
  refine ⟨hc₁,vb _ ⟨?_,hc₂⟩⟩
  rw [← AlgHom.comp_assoc,hc₁]

end
end PhaseTwo.Multiplicity
