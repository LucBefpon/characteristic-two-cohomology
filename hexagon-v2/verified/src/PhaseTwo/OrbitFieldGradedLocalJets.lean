import PhaseTwo.OrbitFieldGradedLocalRealized

/-! # Compatible identifications of all infinitesimal neighborhoods and their symbols -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

variable {q : A →ₐ[K] K} {p : B →ₐ[K] K}
    {s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)}


def cut (p : B →ₐ[K] K) {m n : ℕ} (h : m ≤ n) : Jets p n →ₐ[K] Jets p m :=
  Ideal.Quotient.liftₐ _ (jet p m) (fun _ ha =>
    (jet_eq_zero p m _).mpr (Ideal.pow_le_pow_right (Nat.succ_le_succ h) ha))

theorem cut_jet (p : B →ₐ[K] K) {m n : ℕ} (h : m ≤ n) (y : B) :
    cut p h (jet p n y) = jet p m y := rfl

structure Coordinated (s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p))
    (e : ∀ n, Jets q n ≃ₐ[K] Jets p n) : Prop where
  commute : ∀ {m n : ℕ} (h : m ≤ n) (x : Jets q n), cut p h (e n x) = e m (cut q h x)
  marked : ∀ n (x : Jets q n), residue p n (e n x) = residue q n x
  symbol : ∀ {i n : ℕ}, i ≤ n → ∀ {a : A} {b : B} (ha : a ∈ (RingHom.ker q)^i),
    e n (jet q n a) = jet p n b → ∃ hb : b ∈ (RingHom.ker p)^i,
      s (term (adic (RingHom.ker q)) i a ha) = term (adic (RingHom.ker p)) i b hb

theorem Realized.jets (h : Realized s) : ∃ e, Coordinated s e := by
  obtain ⟨D,_,_,_,w,f,g,hf,hg,hj,hk,he⟩ := h
  have hfj := (jet_iff_graded hf).mp hj
  have hgj := (jet_iff_graded hg).mp hk
  choose l hl using filtered_jets hfj
  choose r hr using filtered_jets hgj
  let e := fun n => (l n).trans (r n).symm
  have hs (n) (x : Jets q n) : r n (e n x) = l n x := (r n).apply_symm_apply _
  have pair {n : ℕ} {a : A} {b : B} (h : e n (jet q n a) = jet p n b) :
      f a - g b ∈ (RingHom.ker w)^(n+1) := by
    rw [← jet_eq,← hl,← hr,← hs,h]
  refine ⟨e,?_,?_,?_⟩
  · intro m n h x
    obtain ⟨a,rfl⟩ := jet_surj q n x
    obtain ⟨b,hb⟩ := jet_surj p n (e n (jet q n a))
    apply (r m).injective
    rw [hs,← hb,cut_jet,cut_jet,hr,hl,eq_comm,jet_eq]
    exact Ideal.pow_le_pow_right (Nat.succ_le_succ h) (pair hb.symm)
  · intro n x
    obtain ⟨a,rfl⟩ := jet_surj q n x
    obtain ⟨b,hb⟩ := jet_surj p n (e n (jet q n a))
    rw [← hb,residue_jet,residue_jet,← hg,← hf,AlgHom.comp_apply,AlgHom.comp_apply,eq_comm]
    have hm : f a - g b ∈ RingHom.ker w := Ideal.pow_le_self n.succ_ne_zero (pair hb.symm)
    rwa [RingHom.mem_ker,map_sub,sub_eq_zero] at hm
  intro i n hin a b ha hab
  have hm := Ideal.pow_le_pow_right (Nat.succ_le_succ hin) (pair hab)
  have hg' : g b ∈ (RingHom.ker w)^i := by
    have ht := (RingHom.ker w ^ i).sub_mem (preserves_power hf i ha)
      (Ideal.pow_le_pow_right i.le_succ hm)
    rwa [sub_sub_cancel] at ht
  refine ⟨filtered_strict hgj.injective _ hg',hgj.injective ?_⟩
  rw [← he,gradedArrow_term,gradedArrow_term,term_eq_iff]
  exact hm

end
end PhaseTwo.OrbitFieldGradedLocal
