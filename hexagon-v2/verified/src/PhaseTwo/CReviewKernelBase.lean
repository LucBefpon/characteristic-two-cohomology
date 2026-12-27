import PhaseTwo.CReview
import LeviCheck.Rational

/-!
# Rational good filtrations of restriction kernels with prescribed labels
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


/-- Each nonconstant step is a costandard quotient for an allowed label. -/
def Step (X : G.AlgebraAction B) (P : d.Λ → Prop) (U T : Submodule K B) : Prop :=
  U ≤ T ∧ ∃ hs : ∀ (g : G.Point K), ∀ x ∈ T, X.act g x ∈ T,
    U = T ∨ ∃ i : d.Λ, P i ∧ ∃ p : T →ₗ[K] d.nabla i.val,
      Function.Surjective p ∧ (∀ x, p x = 0 ↔ x.val ∈ U) ∧
      ∀ (g : G.Point K) (x : T), p ⟨X.act g x.val,hs g x.val x.property⟩ =
        inducedAct d.weights i.val g (p x)

/-- The stage filtration is inside the original representation. Its scalar
extensions exhaust the genuine kernel on arbitrary commutative test rings. -/
def Good (sep : G.separating) (X : G.AlgebraAction B) (P : d.Λ → Prop) (f : B →ₐ[K] C) : Prop :=
  Function.Surjective f ∧
  ∃ H : GoodFiltrationSub d X.rep (LinearMap.ker f.toLinearMap),
    RationalSub H sep ∧ (∀ n, Step X P (H.stage n) (H.stage (n+1))) ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] B),
      (∃ n, x ∈ SubStages.over H R n) ↔ x ∈ (f.toLinearMap.baseChange R).ker

theorem of_steps (sep : G.separating) (hf : Function.Surjective f)
    (W : ℕ → Submodule K B) (h₀ : W 0 = ⊥)
    (h : ∀ n, Step X P (W n) (W (n+1)))
    (he : ∀ x, f x = 0 ↔ ∃ n, x ∈ W n) :
    Good sep X P f := by
  have hs (n : ℕ) (g : G.Point K) (x : B) (hx : x ∈ W n) : X.rep.onPoints g x ∈ W n := by
    rw [X.act_rep]
    cases n with
    | zero => rw [h₀] at hx ⊢; rw [(Submodule.mem_bot K).mp hx,map_zero]; exact Submodule.zero_mem _
    | succ n => exact (h n).2.choose g x hx
  have ht : ∃ H : GoodFiltrationSub d X.rep (LinearMap.ker f.toLinearMap), H.stage = W := by
    refine ⟨⟨W,h₀,monotone_nat_of_le_succ (fun n => (h n).1),
      fun n x hx => (he x).mpr ⟨n,hx⟩,fun x hx => (he x).mp hx,hs,?_⟩,rfl⟩
    intro n
    rcases (h n).2.choose_spec with h' | ⟨i,_,p,hp,hk,ht⟩
    · exact Or.inl h'
    refine Or.inr ⟨i.val,i.property.2,p,hp,hk,fun g x => ?_⟩
    exact (congrArg p (Subtype.ext (X.act_rep g x.val))).trans (ht g x)
  obtain ⟨H,hH⟩ := ht
  exact ⟨hf,H,rational_sub H sep,by rw [hH]; exact h,
    fun R _ _ x => SubStages.over_kernel R (f := f.toLinearMap) hf H x⟩

theorem ambient (sep : G.separating) {u : d.UpperIso X} {v : d.HeightIso X}
    (h : RestrictionResult d X Y u v f) (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔
      i.val ∈ FaceData.face d J) :
    Good sep X (fun i : d.Λ => i.val ∉ FaceData.face d J) f := by
  obtain ⟨W,hs,h₀,hm,he,ht⟩ := h.ker_good
  refine of_steps sep h.surjective W h₀ (fun n => ⟨hm (Nat.le_succ n),hs _,?_⟩) he
  rcases ht n with e | ⟨i,hi,p,hp,hk,ha⟩
  · exact Or.inl e
  exact Or.inr ⟨i,fun h' => hi ((hf i).mpr h'),p,hp,hk,ha⟩

end PhaseTwo.CReview.Kernel
end
