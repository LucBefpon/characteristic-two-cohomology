import PhaseTwo.GaloisLayerFiltration

/-! # A finite filtration through every height in a single degree -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (a : Layers V R)

theorem Filtration.finished {a : Layers V R} {base : ℕ → Submodule K M}
    {T : Submodule K M} [Module.Finite K T] (J : Filtration a base T) :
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

theorem degree_filtration (q : ℕ) :
    ∃ J : Filtration a (fun _ => ⊥) (D q),
      (∃ n, J.stage n = D q) ∧ ∀ m, ∃ n, J.stage n = R q m := by
  let f (n : ℕ) := R q ((n : ℤ)-1)
  have hz : f 0 = ⊥ := by simp only [f,Nat.cast_zero,zero_sub,b.negative]
  have ht (m : ℤ) : ∃ n : ℕ, f n = R q m := by
    rcases le_or_gt (-1) m with h|h
    · exact ⟨(m+1).toNat,congrArg (R q) (by omega)⟩
    have he := bot_unique (le_trans (b.mono q h.le) (b.negative q).le)
    exact ⟨0,by rw [hz,he]⟩
  have hex (x : M) (hx : x ∈ D q) : ∃ n, x ∈ f n := by
    obtain ⟨m,hm⟩ := b.exhaustive q x hx
    obtain ⟨n,hn⟩ := ht m
    exact ⟨n,hn.ge hm⟩
  have hstep (n : ℕ) : CharTwo.Chain (Link a (fun _ => ⊥)) (f n) (f (n+1)) := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact series b a q n
  let := b.finite q
  have hf (n : ℕ) : Module.Finite K (f n) :=
    Module.Finite.of_injective (Submodule.inclusion (b.le q _)) (Submodule.inclusion_injective _)
  obtain ⟨J,hJ⟩ := GaloisLayer.join hz (fun _ => b.le q _) hex hf
    (fun _ => level_stable a q _) hstep
  refine ⟨J,J.finished,fun m => ?_⟩
  obtain ⟨n,hn⟩ := ht m
  obtain ⟨i,hi⟩ := hJ n
  exact ⟨i,hi.trans hn⟩

end PhaseTwo.GaloisLayer
