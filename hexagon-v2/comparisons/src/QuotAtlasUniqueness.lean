import QuotAtlasTorsor

/-! Comparison after constructing a quotient. A second presentation
is only required to be invariant and universal on invariant maps. We recover the actual
cover, kernel pair, and unique isomorphism over the group for it. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {J : G.SubgroupEquations} {P Q : Target K} {π : Morphism (groupFunctor G) P}
    {σ : Morphism (groupFunctor G) Q} {f : Morphism P Q} {g : Morphism Q P}

theorem move_homogeneous (h : Homogeneous J π)
    (hf : f.comp π = σ) (hg : g.comp σ = π) (hi : f.comp g = idTest Q) :
    Homogeneous J σ := by
  constructor
  · intro S _ _ q
    obtain ⟨T,_,_,u,x,hu,hx,hw⟩ := h.cover (g.app q)
    have eq : f.app (g.app q) = q :=
      congrArg (fun m : Morphism Q Q => m.app q) hi
    have he : Q.map u q = σ.app x :=
      (congrArg (Q.map u) eq.symm).trans ((f.nat u (g.app q)).trans
        ((congrArg (fun p => f.app p) hx).trans (compared hf x)))
    refine ⟨T,_,_,u,x,hu,he,?_⟩
    intro W _ _ l z hz
    exact hw l z ((g.nat l q).trans
      ((congrArg (fun p => g.app p) hz).trans (compared hg z)))
  intro S _ _ x z
  rw [←h.fibers]
  exact ⟨fun he => (compared hg x).symm.trans
    ((congrArg (fun p => g.app p) he).trans (compared hg z)),
    fun he => (compared hf x).symm.trans
      ((congrArg (fun p => f.app p) he).trans (compared hf z))⟩

theorem compare_alternate (h : Homogeneous J π) (σ : Morphism (groupFunctor G) Q)
    (inv : Invariant J σ) (hσ : ∀ (R : Target K) (a : Morphism (groupFunctor G) R),
      Invariant J a → ∃! m : Morphism Q R, m.comp σ = a) :
    Homogeneous J σ ∧
      ∃! g : Morphism Q P, g.comp σ = π ∧
        ∃ f : Morphism P Q, f.comp π = σ ∧ f.comp g = idTest Q ∧ g.comp f = idTest P := by
  obtain ⟨g,hg,ug⟩ := hσ P π h.invariant
  obtain ⟨f,hf,_⟩ := h.quotient inv
  have hi : f.comp g = idTest Q := (hσ Q σ inv).unique (by
    change f.comp (g.comp σ) = σ
    rw [hg,hf]) rfl
  have hj : g.comp f = idTest P := Covered.epi h.cover (by
    change g.comp (f.comp π) = π
    rw [hf,hg])
  exact ⟨move_homogeneous h hf hg hi,g,⟨hg,f,hf,hi,hj⟩,fun g' hg' => ug g' hg'.1⟩

#print axioms move_homogeneous
#print axioms compare_alternate

end
end QuotAtlas
