import PhaseTwo.CReviewKernelRows

/-!
# Rational costandard filtration on a nested kernel
-/

noncomputable section
namespace PhaseTwo.CReview.Kernel

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep LeviCheck
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A B C : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J L : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {P : d.Λ → Prop} {T U : Submodule K B}


variable {r : Orbit.Rows d J X} {s : Orbit.Rows d L Y}
  {m : ℤ} {x : B} {S : Finset (FaceData.face d J)} {i : FaceData.face d J}

def difference (d : F.Data) (J L : Finset F.P) (i : d.Λ) : Prop :=
  i.val ∈ FaceData.face d J ∧ i.val ∉ FaceData.face d L

theorem step (a : Change r s f) (hi : i ∉ S) (hm : d.height i.val = m)
    (hl : i.val ∉ FaceData.face d L) :
    Step X (difference d J L) (part r f m S) (part r f m (insert i S)) := by
  refine ⟨?_,stable a _ _,Or.inr ⟨faceToΛ d J i,⟨i.property,hl⟩,entry r f m (insert i S) i,
    entry_surj a hm (Finset.mem_insert_self _ _) hl,?_,?_⟩⟩
  · rintro x ⟨⟨hx,h⟩,hz⟩
    exact ⟨⟨hx,fun j hj => h j (fun hj' => hj (Finset.mem_insert_of_mem hj'))⟩,hz⟩
  · intro x
    obtain ⟨⟨hx,h⟩,hz⟩ := x.property
    constructor
    · intro hk
      refine ⟨⟨hx,fun j hj => ?_⟩,hz⟩
      by_cases e : j = i
      · subst j
        exact hk
      exact h j (by simp only [Finset.mem_insert,not_or]; exact ⟨e,hj⟩)
    rintro ⟨⟨_,h'⟩,_⟩
    exact h' i hi
  intro g x
  exact Subtype.ext (funext (r.action m x.val x.property.1.choose g i))

theorem height_chain (a : Change r s f) (e : d.Expansion) (m : ℤ) :
    CharTwo.Chain (fun U T => T ≤ LinearMap.ker f.toLinearMap ∧
      Step X (difference d J L) U T)
      (d.W X.rep (m-1) ⊓ LinearMap.ker f.toLinearMap)
      (d.W X.rep m ⊓ LinearMap.ker f.toLinearMap) := by
  suffices h : ∀ S ⊆ (faceHeightRow e J m).filter (fun j => j.val ∉ FaceData.face d L),
      CharTwo.Chain (fun U T => T ≤ LinearMap.ker f.toLinearMap ∧
        Step X (difference d J L) U T) (part r f m ∅) (part r f m S) by
    have ht := h _ (Finset.Subset.refl _)
    rw [full a e m,part,r.empty] at ht
    exact ht
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => CharTwo.Chain.refl _
  | insert i S hi ih =>
    intro hs
    have hm := Finset.mem_filter.mp (hs (Finset.mem_insert_self i S))
    exact (ih (fun _ hj => hs (Finset.mem_insert_of_mem hj))).snoc
      ⟨inf_le_right,step a hi (mem_faceHeightRow.mp hm.1) hm.2⟩

theorem nested_good (sep : G.separating) (a : Change r s f) (e : d.Expansion) :
    Good sep X (difference d J L) f := by
  let W (n : ℕ) := d.W X.rep ((n : ℤ)-1) ⊓ LinearMap.ker f.toLinearMap
  have hl (n : ℕ) : CharTwo.Chain (fun U T => T ≤ LinearMap.ker f.toLinearMap ∧
      Step X (difference d J L) U T) (W n) (W (n+1)) := by
    dsimp only [W]
    rw [show (((n+1 : ℕ) : ℤ)-1) = n by omega]
    exact height_chain a e n
  have hs (n : ℕ) (g : G.Point K) (x : B) (hx : x ∈ W n) : X.act g x ∈ W n := by
    refine ⟨d.W_act X hx.1 g,?_⟩
    change f (X.act g x) = 0
    rw [a.equiv,show f x = 0 from hx.2,map_zero]
  obtain ⟨u,h₀,hf,hr⟩ := CharTwo.Chain.join W hl
    (fun n => ⟨inf_le_right,le_rfl,hs n,Or.inl rfl⟩)
  have bot : u 0 = ⊥ := h₀.trans (by simp only [W,Nat.cast_zero,zero_sub,r.bottom,bot_inf_eq])
  have ho : Function.Surjective f := by
    intro y
    obtain ⟨m,hy⟩ := d.W_exhaustive Y.rep y
    rw [← a.strict m] at hy
    obtain ⟨z,_,hz⟩ := hy
    exact ⟨z,hz⟩
  apply of_steps sep ho u bot (fun n => (hf n).2)
  intro x
  constructor
  · intro hx
    obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
    obtain ⟨j,hj⟩ := hr (m.toNat+1)
    exact ⟨j,hj ▸ (show x ∈ W (m.toNat+1) from ⟨d.W_mono X.rep (by omega) hm,hx⟩)⟩
  rintro ⟨n,hn⟩
  cases n with
  | zero => rw [bot,Submodule.mem_bot] at hn; rw [hn,map_zero]
  | succ n => exact (hf n).1 hn

end PhaseTwo.CReview.Kernel
end
