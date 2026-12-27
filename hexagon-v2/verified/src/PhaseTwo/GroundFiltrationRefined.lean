import PhaseTwo.GroundFiltrationRefine
import PhaseTwo.GroundFiltrationGood

/-! # A finite good filtration refining every integral height bound -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}



theorem Filtration.finished [Module.Finite K T] (J : Filtration d V T) :
    ∃ i, J.stage i = T := by
  let b := Module.finBasis K T
  choose n hn using fun i => J.exhaustive (b i).val (b i).property
  refine ⟨Finset.univ.sup n,le_antisymm (J.le _) (fun x hx => ?_)⟩
  let y : T := ⟨x,hx⟩
  have he : ∑ i, (b.repr y) i • (b i).val = x := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr y)
  rw [← he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (J.mono (Finset.le_sup (f := n) hi) (hn i))

theorem Filtration.series (J : Filtration d V T) {i : ℕ} (hi : J.stage i = T) :
    Series d V ⊥ T := ⟨i,J.stage,J.zero,hi,fun n _ =>
      ⟨J.mono (Nat.le_succ n),J.stable _,J.factor _⟩⟩

/-- A finite good filtration through all height cuts, together with
actual equivariant splittings into induced modules of the layers. -/
structure Refined (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (T : Submodule K M) (R : ℤ → Submodule K M) (c : F.P → ℕ) : Prop where
  finite : Module.Finite K T
  stable : V.CoeffStable T
  split : ∀ m, ∃ a : Pair V (R (m-1)) (R m),
    Nonempty (Split d a.layer m (fun μ => if d.height μ = m then c μ else 0))
  filtration : ∃ J : Filtration d V T, (∃ i, J.stage i = T) ∧ ∀ m, ∃ j, J.stage j = R m

variable {R : ℤ → Submodule K M} {c : F.P → ℕ}

theorem Refined.series (h : Refined d V T R c) : Series d V ⊥ T := by
  obtain ⟨J,⟨i,hi⟩,_⟩ := h.filtration
  exact J.series hi

theorem refine_layers (hf : Module.Finite K T) (ht : V.CoeffStable T)
    (h₀ : R (-1) = ⊥) (hm : Monotone R) (hs : ∀ m, V.CoeffStable (R m))
    (hl : ∀ m, R m ≤ T) (he : ∀ x ∈ T, ∃ m, x ∈ R m)
    (hc : ∀ m, ∃ a : Pair V (R (m-1)) (R m),
      Nonempty (Split d a.layer m (fun μ => if d.height μ = m then c μ else 0))) :
    Refined d V T R c := by
  let B (n : ℕ) := R ((n:ℤ)-1)
  have heq (m : ℤ) : ∃ n, B n = R m := by
    rcases le_or_gt (-1) m with h|h
    · exact ⟨(m+1).toNat,congrArg R (by omega)⟩
    have h' : R m = ⊥ := bot_unique (le_trans (hm h.le) h₀.le)
    exact ⟨0,by simp [B,h',h₀]⟩
  have hb (n : ℕ) : Module.Finite K (B n) :=
    Module.Finite.of_injective (Submodule.inclusion (hl _)) (Submodule.inclusion_injective _)
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ B n := by
    obtain ⟨m,hy⟩ := he x hx
    obtain ⟨n,hn⟩ := heq m
    exact ⟨n,hn.ge hy⟩
  have steps (n : ℕ) : Series d V (B n) (B (n+1)) := by
    obtain ⟨a,⟨s⟩⟩ := hc n
    simpa only [B,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using s.series (hm (by omega))
  obtain ⟨J,hJ⟩ := join (R := B) (by simp [B,h₀]) (fun n => hs _) hb (fun n => hl _) hex steps
  refine ⟨hf,ht,hc,J,J.finished,fun m => ?_⟩
  obtain ⟨n,hn⟩ := heq m
  obtain ⟨j,hj⟩ := hJ n
  exact ⟨j,hj.trans hn⟩

end
end PhaseTwo.GroundFiltration
