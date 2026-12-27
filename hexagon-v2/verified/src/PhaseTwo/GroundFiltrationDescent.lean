import PhaseTwo.GroundFiltrationRefined
import PhaseTwo.GroundFiltrationStable
import PhaseTwo.GroundFiltrationLayer
import PhaseTwo.HeightLeviDominant

/-! # Ground-field good filtrations through each height cut -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open UpperField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S}
open HeightField HeightKernel ABDegree CharTwo.Symbol
variable [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {T : Submodule K R} {D : ℤ → Submodule K R} {U : Submodule L (Untwist L S)}


omit [CharP K 2] in
theorem negative (red : (G.extendField L).Reductive) (d : F.Data)
    (Z : (G.extendField L).Representation N) : d.W Z (-1) = ⊥ := by
  refine bot_unique (fun x hx => (Submodule.mem_bot L).mpr ?_)
  apply (d.split Z).zero_of_proj
  intro μ
  by_contra hn
  have hp := (d.split Z).proj_mem (fun t _ => (d.split Z).level_stable (-1) t) hx μ
  have ha := HeightLevi.W_absolute red d Z hp ((d.split Z).weight_proj μ x) hn
  have he : 0 ≤ HeightLevi.absolute d μ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  omega

theorem finite_descent (red : G.Reductive) (hs : Matches F σ)
    (h : FiniteGood d p.ordinary.rep U
      ((G.extendField L).separating_of_smooth (red.extendField L).smooth))
    (ht : Untwist.sub (extendSpace p.scalar T) = U)
    (hd : ∀ m, Untwist.sub (extendSpace p.scalar (D m)) = U ⊓ d.W p.ordinary.rep m) :
    Refined d X.rep T D (HeightKernel.multiplicity d p.ordinary.rep U) := by
  have hg := h
  obtain ⟨J,_,hf,n,hn⟩ := hg
  have hu : Module.Finite L U := hn ▸ (hf n).1
  have hT : Module.Finite K T := by
    rw [← ht] at hu
    let := ABDimension.finite_of_untwisted (extendSpace p.scalar T)
    exact ABDimension.descend_finite (restrictSpace p.scalar T _ rfl)
  have hU : Weights.Stable p.ordinary.rep.onPoints U := by
    rw [← hn]
    exact J.stable _
  have hV : X.rep.CoeffStable T := stable p red.smooth (by rw [ht]; exact hU)
  have hD (m : ℤ) : X.rep.CoeffStable (D m) := by
    apply stable p red.smooth
    rw [hd]
    exact fun g x hx => ⟨hU g x hx.1,(d.split _).level_stable m g x hx.2⟩
  have he (x : R) (m : ℤ) : x ∈ D m ↔ x ∈ T ∧
      Untwist.of L S (i x) ∈ d.W p.ordinary.rep m := by
    have heq (P : Submodule K R) :
        x ∈ P ↔ Untwist.of L S (i x) ∈ Untwist.sub (extendSpace p.scalar P) :=
      (mem_ground_extend p.scalar P x).symm
    rw [heq,heq T,ht,hd]
    exact Iff.rfl
  have hm : Monotone D := fun a b h x hx => (he x b).mpr
    ⟨((he x a).mp hx).1,d.W_mono _ h ((he x a).mp hx).2⟩
  refine refine_layers hT hV ?_ hm hD (fun m x hx => ((he x m).mp hx).1) ?_ ?_
  · refine bot_unique (fun x hx => (Submodule.mem_bot K).mpr ?_)
    have hz := ((he x (-1)).mp hx).2
    rw [negative (red.extendField L),Submodule.mem_bot] at hz
    exact p.scalar.injective (((Untwist.of L S).injective (hz.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  · intro x hx
    obtain ⟨m,hm⟩ := d.W_exhaustive p.ordinary.rep (Untwist.of L S (i x))
    exact ⟨m,(he x m).mpr ⟨hx,hm⟩⟩
  intro m
  obtain ⟨a⟩ := pair_exists (hD (m-1)) (hD m)
  exact ⟨a,layer_split p red hs h (hd _) (hd _) (hm (by omega)) a⟩

end
end PhaseTwo.GroundFiltration
