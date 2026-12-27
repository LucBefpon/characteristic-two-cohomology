import PhaseTwo.GaloisFiltrationDegree

/-! # Concatenating the homogeneous chains while retaining all their stages -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open GroundFiltration

include b

theorem Columns.assemble (J : ∀ q, r.Filtration X (fun _ => ⊥) (D q)) :
    ∃ F : r.Filtration X (cutoff D) ⊤,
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
  have hex (x : R) (hx : x ∈ (⊤ : Submodule K R)) : ∃ n, x ∈ f n := by
    obtain ⟨q,hq⟩ := GroundSequence.cutoff_exhaustive b.sum x hx
    obtain ⟨n,hn,ht'⟩ := reach q 0 (Nat.zero_le _)
    exact ⟨n,by unfold f; rwa [hn,ht',h₀]⟩
  have hfin (n : ℕ) : Module.Finite K (f n) :=
    Module.Finite.iff_fg.mpr ((Submodule.fg_finset_sup (Finset.range (a n)) D
      (fun j _ => Module.Finite.iff_fg.mp (b.finite j))).sup
        (Module.Finite.iff_fg.mp (((J (a n)).strict (t n)).1)))
  have hstep (n : ℕ) : r.Link X (cutoff D) (f n) (f (n+1)) := by
    unfold f
    rcases hs n with ⟨h,k⟩|⟨h,k,l⟩
    · rw [h,k]
      exact r.append b ((J (a n)).step (t n)) ((J (a n)).le _)
    rw [h,k,l,hj,h₀]
    exact ⟨le_rfl,b.cutoff_stable _,Or.inl rfl⟩
  obtain ⟨F,hF⟩ := strictify hz (fun _ => le_top) hex hfin hstep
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

theorem Columns.global_filtration :
    ∃ F : r.Filtration X (cutoff D) ⊤,
      (∀ q, ∃ i, F.stage i = cutoff D q) ∧
      ∀ q m, ∃ i, F.stage i = cutoff D q ⊔ level U D q m := by
  choose J hJ using fun q => r.degree_filtration b q
  obtain ⟨F,hF⟩ := r.assemble b J
  refine ⟨F,fun q => ?_,fun q m => ?_⟩
  · obtain ⟨i,hi⟩ := hF q 0
    exact ⟨i,by rw [hi,(J q).zero,sup_bot_eq]⟩
  obtain ⟨n,hn⟩ := (hJ q).2 m
  obtain ⟨i,hi⟩ := hF q n
  exact ⟨i,by rw [hi,hn]⟩

end PhaseTwo.GaloisFiltration
