import CharTwo.BarAlternateRestrictionComparison

/-!
# Characterization by a homotopy-commutative square

For every comparison of the restricted source with the target, the
induced map on Ext is characterized on homogeneous representatives by
a homotopy of the square. The homotopy has degree q−1.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

variable [CharP K 2]

namespace Comparison

variable {F R S} (u : Comparison F R S) (T : R.cycles) (D : S.cycles)

def right : Map R S := u.map.comp (T.val.restrictScalars K)

def left : Map R S := (D.val.restrictScalars K).comp u.map

theorem right_apply (x : R.space) : u.right T x = u.map (T.val x) := rfl

theorem left_apply (x : R.space) : u.left D x = D.val (u.map x) := rfl

theorem right_linear : Linear F (u.right T) := by
  intro a x
  rw [right_apply,right_apply,map_smul,u.linear a _]

theorem left_linear : Linear F (u.left D) := by
  intro a x
  rw [left_apply,left_apply,u.linear a _,map_smul]

theorem right_chain : Chain R S (u.right T) :=
  fun x => (u.chain _).trans (congrArg u.map (R.closed T x))

theorem left_chain : Chain R S (u.left D) :=
  fun x => (S.closed D _).trans (congrArg D.val (u.chain x))

theorem right_degree {q : ℕ} (hT : R.Raises R T.val q) : Raises R S (u.right T) q :=
  fun n x hx => u.degree _ _ (hT n x hx)

theorem left_degree {q : ℕ} (hD : S.Raises S D.val q) : Raises R S (u.left D) q :=
  fun n x hx => hD _ _ (u.degree n x hx)

theorem classOf_iff (hF : ∀ a, θ (F a) = ε a) {q : ℕ}
    (hT : R.Raises R T.val q) (hD : S.Raises S D.val q) :
    S.classOf q (u.onCycle hF (R.restrict T hT)) = S.classOf q (S.restrict D hD) ↔
      GradedHomotopic F R S q (u.right T) (u.left D) := by
  rw [S.classOf_eq_iff,graded_iff hF (u.right_linear T) (u.left_linear D)
    (u.right_chain T) (u.left_chain D) (u.right_degree T hT) (u.left_degree D hD)]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,fun c => ?_⟩
    rw [LinearMap.sub_apply,right_apply,left_apply,u.start]
    exact LinearMap.congr_fun hw (c : Ground ε)
  · rintro ⟨w,hw⟩
    refine ⟨w,LinearMap.ext fun c => ?_⟩
    have he := hw (val ε c)
    rw [LinearMap.sub_apply,right_apply,left_apply,u.start] at he
    exact he

end Comparison

variable [Module.Finite K A] [Module.Finite K B] (hF : ∀ a, θ (F a) = ε a)
  (u : Comparison F R S)

theorem square_iff {q : ℕ} {T : R.cycles} {D : S.cycles}
    (hT : R.Raises R T.val q) (hD : S.Raises S D.val q) :
    transport F R S hF (R.cls T) = S.cls D ↔
      GradedHomotopic F R S q (u.right T) (u.left D) := by
  rw [← R.fromHom_restrict T hT,← S.fromHom_restrict D hD,natural F R S hF u,
    (S.fromHom_injective q).eq_iff,u.classOf_iff T D hF hT hD]

include hF in
theorem square_exists {q : ℕ} {T : R.cycles} (hT : R.Raises R T.val q) :
    ∃ D : S.cycles, S.Raises S D.val q ∧
      GradedHomotopic F R S q (u.right T) (u.left D) := by
  obtain ⟨D,hD,he⟩ := transport_degree F R S hF (q := q) (x := R.cls T) ⟨T,hT,rfl⟩
  exact ⟨D,hD,(square_iff F R S hF u hT hD).mp he.symm⟩

theorem same_algebra (P : Model ε) (x : P.Ext) :
    transport (AlgHom.id K A) P S (fun _ => rfl) x = P.equiv S x := by
  obtain ⟨y,rfl⟩ := (bar P).surjective x
  refine (transport_bar (AlgHom.id K A) P S (fun _ => rfl) y).trans ?_
  have he : augmentedMap (AlgHom.id K A) (η := ε) (ε := ε) (fun _ => rfl) y = y :=
    DFunLike.congr_fun (Bar.map_id (K := K) (V := V ε)) _
  exact (congrArg (bar S) he).trans (DFunLike.congr_fun (bar_trans P S).symm y)

end
end CharTwo.Bar.Alternate.Restriction
