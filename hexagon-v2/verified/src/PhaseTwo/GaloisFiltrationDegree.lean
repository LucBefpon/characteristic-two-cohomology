import PhaseTwo.GaloisFiltrationFiltration

/-! # A finite sequence in each degree through every height cut -/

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

theorem Columns.Filtration.finished {r : Columns U Y D E I} {base : ℕ → Submodule K R}
    {T : Submodule K R} [Module.Finite K T] (J : r.Filtration X base T) :
    ∃ i, J.stage i = T := by
  let v := Module.finBasis K T
  choose n hn using fun i => J.exhaustive (v i).val (v i).property
  refine ⟨Finset.univ.sup n,le_antisymm (J.le _) fun x hx => ?_⟩
  let y : T := ⟨x,hx⟩
  have he : ∑ i, (v.repr y) i • (v i).val = x := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (v.sum_repr y)
  rw [← he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (J.mono (Finset.le_sup (f := n) hi) (hn i))

include b

theorem Columns.degree_filtration (q : ℕ) :
    ∃ J : r.Filtration X (fun _ => ⊥) (D q),
      (∃ n, J.stage n = D q) ∧ ∀ m, ∃ n, J.stage n = level U D q m := by
  let f (n : ℕ) := level U D q ((n : ℤ)-1)
  have hz : f 0 = ⊥ := by simp only [f,level,Nat.cast_zero,zero_sub,b.negative,inf_bot_eq]
  have ht (m : ℤ) : ∃ n : ℕ, f n = level U D q m := by
    rcases le_or_gt (-1) m with h|h
    · exact ⟨(m+1).toNat,congrArg (level U D q) (by omega)⟩
    have he := bot_unique (le_trans (U.mono h.le) b.negative.le)
    exact ⟨0,by rw [hz,level,he,inf_bot_eq]⟩
  have hex (x : R) (hx : x ∈ D q) : ∃ n, x ∈ f n := by
    obtain ⟨m,hm⟩ := U.exhaustive x
    obtain ⟨n,hn⟩ := ht m
    exact ⟨n,hn.ge (show x ∈ level U D q m from ⟨hx,hm⟩)⟩
  have hstep (n : ℕ) : CharTwo.Chain (r.Link X (fun _ => ⊥)) (f n) (f (n+1)) := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact r.series b q n
  obtain ⟨J,hJ⟩ := GaloisFiltration.join hz (fun _ => inf_le_left) hex
    (fun _ => b.level_finite q _) (fun _ => b.level_stable q _) hstep
  let := b.finite q
  refine ⟨J,J.finished,fun m => ?_⟩
  obtain ⟨n,hn⟩ := ht m
  obtain ⟨i,hi⟩ := hJ n
  exact ⟨i,hi.trans hn⟩

end PhaseTwo.GaloisFiltration
