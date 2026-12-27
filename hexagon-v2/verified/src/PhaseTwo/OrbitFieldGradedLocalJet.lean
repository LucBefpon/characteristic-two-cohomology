import PhaseTwo.OrbitFieldGradedLocalLinearIso

/-! # Detecting pointed étaleness by the full associated graded map -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


variable {q : A →ₐ[K] K} {p : B →ₐ[K] K} {f : A →ₐ[K] B}
    {h : p.comp f = q}

theorem filtered_strict (hi : Function.Injective (gradedArrow h))
    (n : ℕ) {a : A} (ha : f a ∈ (RingHom.ker p)^n) : a ∈ (RingHom.ker q)^n := by
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    have hu := ih (Ideal.pow_le_pow_right n.le_succ ha)
    have ht : term (adic (RingHom.ker q)) n a hu = 0 := by
      apply hi
      rw [gradedArrow_term,map_zero,term_eq_zero_iff]
      exact ha
    exact (term_eq_zero_iff (adic (RingHom.ker q)) hu).mp ht

theorem filtered_dense (hs : Function.Surjective (gradedArrow h))
    (n : ℕ) (b : B) : ∃ a : A, f a - b ∈ (RingHom.ker p)^n := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top];trivial⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have ht : term (adic (RingHom.ker p)) n (f a - b) ha ∈ piece K (RingHom.ker p) n :=
      mem_piece.mpr ⟨_,_,rfl⟩
    have hg : Cone.Preserves (gradedArrow h) := by
      intro d x hx
      obtain ⟨y,hy,rfl⟩ := mem_piece.mp hx
      rw [gradedArrow_term]
      exact mem_piece.mpr ⟨_,_,rfl⟩
    obtain ⟨x,hx,he⟩ := hg.onto hs ht
    obtain ⟨c,hc,rfl⟩ := mem_piece.mp hx
    rw [gradedArrow_term,term_eq_iff] at he
    exact ⟨a-c,by rw [map_sub,show f a - f c - b = -(f c - (f a - b)) by abel]
                  exact Submodule.neg_mem _ he⟩

theorem filtered_jets (hg : Function.Bijective (gradedArrow h)) (n : ℕ) :
    ∃ e : Jets q n ≃ₐ[K] Jets p n, ∀ a, e (jet q n a) = jet p n (f a) := by
  have hr : (residue p n).comp ((jet p n).comp f) = q := h
  obtain ⟨g,hg₀,_⟩ := factor_jet hr (residue_power p n)
  have ht (a) : g (jet q n a) = jet p n (f a) := DFunLike.congr_fun hg₀ a
  refine ⟨AlgEquiv.ofBijective g ⟨?_,?_⟩,ht⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := jet_surj q n x
    rw [ht,jet_eq_zero] at hx
    exact (jet_eq_zero _ _ _).mpr (filtered_strict hg.injective _ hx)
  intro y
  obtain ⟨b,rfl⟩ := jet_surj p n y
  obtain ⟨a,ha⟩ := filtered_dense hg.surjective (n+1) b
  exact ⟨jet q n a,by rw [ht,jet_eq];exact ha⟩

theorem jet_of_graded (hg : Function.Bijective (gradedArrow h)) : JetAt f p := by
  intro D _ _ z hz a ha
  obtain ⟨n,hn⟩ := hz
  have hn' : (RingHom.ker z)^(n+1) = ⊥ := by rw [pow_succ,hn,zero_mul];rfl
  obtain ⟨e,he⟩ := filtered_jets hg n
  obtain ⟨u,hu,hu'⟩ := factor_jet (ha.trans h) hn'
  let b := (u.comp e.symm.toAlgHom).comp (jet p n)
  have hb : b.comp f = a := by
    apply AlgHom.ext
    intro t
    change u (e.symm (jet p n (f t))) = a t
    rw [← he,e.symm_apply_apply]
    exact DFunLike.congr_fun hu t
  have hr : z.comp b = p := by
    apply AlgHom.ext
    intro s
    obtain ⟨t,ht⟩ := filtered_dense hg.surjective (n+1) s
    change (z.comp (u.comp e.symm.toAlgHom)) (jet p n s) = p s
    have ht' : jet p n (f t) = jet p n s := (jet_eq _ _ _ _).mpr ht
    rw [← AlgHom.comp_assoc,hu',AlgHom.comp_apply,← ht',← he]
    change residue q n (e.symm (e _)) = _
    rw [e.symm_apply_apply,residue_jet,← h]
    exact congrArg (residue p n) ht'
  refine ⟨b,⟨hr,hb⟩,?_⟩
  rintro c ⟨hc,hc'⟩
  obtain ⟨v,hv,_⟩ := factor_jet hc hn'
  apply AlgHom.ext
  intro s
  obtain ⟨t,ht⟩ := filtered_dense hg.surjective (n+1) s
  have ht' : jet p n s = jet p n (f t) := ((jet_eq _ _ _ _).mpr ht).symm
  rw [← hv,AlgHom.comp_apply,ht',← AlgHom.comp_apply,hv,← AlgHom.comp_apply,hc']
  change a t = u (e.symm (jet p n s))
  rw [ht',← he,e.symm_apply_apply]
  exact (DFunLike.congr_fun hu t).symm

theorem jet_iff_graded (h : p.comp f = q) :
    JetAt f p ↔ Function.Bijective (gradedArrow h) := by
  subst q
  exact ⟨fun u => ⟨u.graded_injective,u.graded_surjective⟩,jet_of_graded⟩

end
end PhaseTwo.OrbitFieldGradedLocal
