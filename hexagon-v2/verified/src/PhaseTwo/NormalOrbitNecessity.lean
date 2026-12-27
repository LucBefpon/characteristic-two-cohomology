import PhaseTwo.NormalOrbitRefine

/-! # Necessity from arbitrary equivariant intermediate algebras over the original field -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

open NormalField

omit [CharP L 2] in
theorem Filtered.split_negative (p : Filtered red X d) :
    bound (red.extendField E) (action E X) (-1) = ⊥ := by
  unfold bound
  rw [← height_scalar _ (action_scalar E X) red,GroundCharacter.original,
    show (height red X).space (-1) = ⊥ from p.negative,
    Submodule.baseChange_bot]

omit [CharP L 2] in
theorem Filtered.split_series (p : Filtered red X d) :
    Nonempty (NormalSplit.Series d (action E X)) := by
  let R := red.extendField E
  let Y := action E X
  let T := fun n : ℕ => bound R Y ((n:ℤ)-1)
  have hc (n : ℕ) : CharTwo.Chain (NormalSplit.Step d Y) (T n) (T (n+1)) := by
    unfold T
    rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
    exact (p.marked n).split.series ((height R Y).mono (by omega))
  obtain ⟨f,hz,hf,hr⟩ := CharTwo.Chain.join T hc
    (fun _ => Or.inl ⟨rfl,height_stable R Y _⟩)
  have he (x) : ∃ n, x ∈ f n := by
    obtain ⟨m,hx⟩ := (height R Y).exhaustive x
    obtain ⟨n,hn⟩ := hr (m.toNat+1)
    exact ⟨n,hn.symm ▸ (show x ∈ T (m.toNat+1) from
      (height R Y).mono (by omega : m ≤ (↑(m.toNat+1 : ℕ) : ℤ)-1) hx)⟩
  refine ⟨⟨f,hz.trans (by simpa only [T,Nat.cast_zero,zero_sub] using p.split_negative),
    monotone_nat_of_le_succ (fun n => (hf n).le),he,?_,hf⟩⟩
  intro n
  cases n with
  | zero => rw [hz]; exact height_stable R Y _
  | succ n => exact (hf n).stable

def Intermediate (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R) (i : B →ₐ[K] R),
    Rep.Intermediate X Y i ∧ Nonempty (Filtered red Y d)

include hs in
theorem necessary (red : G.Reductive) (d : F.Data)
    (h : Intermediate red d (G.coneAction red.smooth)) : DerivedCover.Absolute red := by
  obtain ⟨C,_,_,Y,i,hi,⟨p⟩⟩ := h
  let := (SquarePair.domains (red.extendField E)).1
  let b := cone_scalar red E
  let c := Scalar.Extends.original K E C
  have ht := scalar_intermediate b c (cone_coaction red E) (action_scalar E Y)
    (induced_apply b c i) hi
  apply ((theoremD_extension E red).out 2 1).mp
  exact absolute_of_intermediate (red.extendField E) d
    ⟨_,inferInstance,inferInstance,_,_,ht,p.split_series.map (fun J => J.geometric hs (red.extendField E))⟩

end PhaseTwo.NormalOrbit
