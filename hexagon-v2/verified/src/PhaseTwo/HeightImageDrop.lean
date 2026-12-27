import PhaseTwo.HeightImageProper

/-! # An exact leading projection test and strict height loss in an irreducible component -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {V : G.Representation M} {W : H.Representation N} {f : M →ₗ[K] N}
    (hf : ∀ (g : H.Point K) (x : M), W.onPoints g (f x) = f (V.onPoints (ι.point g) x))
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data)

include redH redG hi h hf

theorem top {m : ℤ} {x : M} (hx : x ∈ u.W V m) (g : H.Point K) {a : F.P}
    (ht : m ≤ d.height a) (hn : (d.split W).proj a (W.onPoints g (f x)) ≠ 0) :
    d.height a = m ∧ d.Dominant a ∧ Retained d u e a := by
  have hy : (d.split W).proj a (W.onPoints g (f x)) ∈ (u.W V m).map f := by
    rw [hf,projection hf h d u]
    exact ⟨_,(u.split V).proj_mem (fun z _ => (u.split V).level_stable m z)
      ((u.split V).level_stable m _ x hx) _,rfl⟩
  have hu := weight_bound hf redG h d u hy ((d.split W).weight_proj a _) hn
  have he := (le_absolute d a).trans (absolute_le redH redG hi h d u a)
  exact ⟨le_antisymm (he.trans hu) ht,(retained_height redH redG hi h d u a).mp
    (le_antisymm he (hu.trans ht))⟩

/-- Criterion for a vector to die under the induced map on height m.
It suffices to inspect the retained dominant weights in the Levi translates. -/
theorem drop_iff {m : ℤ} {x : M} (hx : x ∈ u.W V m) :
    f x ∈ d.W W (m-1) ↔
      ∀ (g : H.Point K) (a : F.P), d.height a = m → d.Dominant a → Retained d u e a →
        f ((u.split V).proj (e a) (V.onPoints (ι.point g) x)) = 0 := by
  constructor
  · intro hy g a ht _ _
    rw [← projection hf h d u,← hf]
    exact hy g a (show m-1 < d.height a by omega)
  intro hs g a ht
  by_contra hn
  change m - 1 < d.height a at ht
  obtain ⟨he,hd,hr⟩ := top hf redH redG hi h d u hx g (a := a) (by omega) hn
  apply hn
  rw [hf,projection hf h d u]
  exact hs g a he hd hr

theorem drop (hp : ¬ Function.Surjective (ι.point (R := K)))
    (hir : u.IndecomposableRoots u.roots) {m : ℤ} (hm : m ≠ 0) :
    (u.W V m).map f ≤ d.W W (m-1) := by
  rintro _ ⟨x,hx,rfl⟩
  apply (drop_iff hf redH redG hi h d u hx).mpr
  intro g a he hd hr
  have hz := no_positive redH redG hi h d u hp hir hr
  exact (hm (he.symm.trans (((absolute_eq_iff d a).mpr hd).symm.trans hz))).elim


end
end PhaseTwo.HeightImage
