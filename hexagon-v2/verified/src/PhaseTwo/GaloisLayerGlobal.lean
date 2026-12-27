import PhaseTwo.GaloisLayerDegree

/-! # Combining the finite filtrations by increasing degree -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (z : Layers V R)
open GroundFiltration

include b

theorem assemble (J : ∀ q, Filtration z (fun _ => ⊥) (D q)) :
    ∃ F : Filtration z (cutoff D) T,
      ∀ q k, ∃ i, F.stage i = cutoff D q ⊔ (J q).stage k := by
  let _ (q) : Module.Finite K (D q) := b.finite q
  choose len hlen using fun q => (J q).finished
  obtain ⟨a,t,⟨ha,ht⟩,_,hs,reach⟩ := GroundSequence.schedule len
  let g (q k : ℕ) := cutoff D q ⊔ (J q).stage k
  let f (n : ℕ) := g (a n) (t n)
  have h₀ (q : ℕ) : g q 0 = cutoff D q := by
    rw [show g q 0 = _ ⊔ _ from rfl,(J q).zero,sup_bot_eq]
  have hj (q : ℕ) : g q (len q) = g (q+1) 0 := by
    rw [h₀,cutoff_succ]
    unfold g
    rw [hlen]
  have hz : f 0 = ⊥ := by
    unfold f
    rw [ha,ht,h₀,cutoff_zero]
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ f n := by
    obtain ⟨q,hq⟩ := GroundSequence.cutoff_exhaustive b.sum x hx
    obtain ⟨n,hn,ht'⟩ := reach q 0 (Nat.zero_le _)
    exact ⟨n,by unfold f; rwa [hn,ht',h₀]⟩
  have hfin (n : ℕ) : Module.Finite K (f n) :=
    Module.Finite.iff_fg.mpr ((Submodule.fg_finset_sup (Finset.range (a n)) D
      (fun j _ => Module.Finite.iff_fg.mp (b.finite j))).sup
        (Module.Finite.iff_fg.mp (((J (a n)).strict (t n)).1)))
  have hstep (n : ℕ) : Link z (cutoff D) (f n) (f (n+1)) := by
    unfold f
    rcases hs n with ⟨h,k⟩|⟨h,k,l⟩
    · rw [h,k]
      exact GaloisLayer.append b z ((J (a n)).step (t n)) ((J (a n)).le _)
    rw [h,k,l,hj,h₀]
    exact ⟨le_rfl,cutoff_stable b z _,Or.inl rfl⟩
  have hle (n) : f n ≤ T := sup_le (Finset.sup_le fun i _ => b.sum.le i)
    (le_trans ((J (a n)).le _) (b.sum.le _))
  obtain ⟨F,hF⟩ := strictify hz hle hex hfin hstep
  refine ⟨F,fun q k => ?_⟩
  obtain ⟨n,hn,hk⟩ := reach q (min k (len q)) (min_le_right _ _)
  obtain ⟨i,hi⟩ := hF n
  refine ⟨i,hi.trans ?_⟩
  unfold f g
  rw [hn,hk]
  rcases le_total k (len q) with h|h
  · rw [min_eq_left h]
  have hJ := le_antisymm ((J q).le k) (le_trans (hlen q).ge ((J q).mono h))
  rw [min_eq_right h,hlen,hJ]

end PhaseTwo.GaloisLayer
