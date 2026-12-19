import CharTwo.VertexStageUniversal
import CharTwo.VertexStageBaseEquiv
import CharTwo.VertexStagePair

/-!
# Comparing the inverse limit and its scheme action after scalar extension

The action on the extended inverse system is formed component by
component using the finite duals. The scalar extension comparison
commutes with these actions over every test algebra.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [IsNoetherianRing R] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} [Module.Finite K (U.space 0)] {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    (n : ℕ) (p : ℤ) (S : Type) [CommRing S] [Algebra K S]

def familyAction {B Γ : Type} [CommRing B] [Group Γ] {M : ℕ → Type}
    [∀ m, AddCommGroup (M m)] [∀ m, Module B (M m)]
    (W : Submodule B (∀ m, M m)) (π : ∀ m, Γ →* Module.End B (M m))
    (st : ∀ (g : Γ) (x : W), (fun m => π m g (x.val m)) ∈ W) :
    Γ →* Module.End B W where
  toFun g := {
    toFun t := ⟨_,st g t⟩
    map_add' a b := Subtype.ext (funext fun m => map_add (π m g) (a.val m) (b.val m))
    map_smul' c a := Subtype.ext (funext fun m => map_smul (π m g) c (a.val m)) }
  map_one' := LinearMap.ext fun t => Subtype.ext (funext fun m => by
    change π m 1 (t.val m) = t.val m
    rw [map_one,one_apply_eq_self])
  map_mul' a b := LinearMap.ext fun t => Subtype.ext (funext fun m => by
    change π m (a*b) (t.val m) = _
    rw [map_mul]
    rfl)

theorem system_stable (g : G.Point S) (t : system S U n p) :
    (fun m => (Y.pieceDual L hd m n (-p)).onTest S g (t.val m)) ∈ system S U n p := by
  intro m k e
  exact (Y.piece_dual_transition L hd e n (-p) S g (t.val k)).symm.trans
    (congrArg ((Y.pieceDual L hd m n (-p)).onTest S g) (t.property e))

def systemAction : G.Point S →* Module.End S (system S U n p) :=
  familyAction (system S U n p) (fun m => (Y.pieceDual L hd m n (-p)).onTest S)
    (Y.system_stable L hd n p S)

theorem system_pair (g : G.Point S) (t : system S U n p) (m : ℕ)
    (x : S ⊗[K] Piece U m n (-p)) :
    pairing ((Y.systemAction L hd n p S g t).val m) x =
      pairing (t.val m) ((Y.piece m n (-p)).onTest S g⁻¹ x) := by
  let := piece_finite L m n (-p)
  exact contra_test hd (Y.piece m n (-p)) g (t.val m) x

variable [Module.Finite K (LocalCohomology U n (-p))]

theorem base_equivariant (g : G.Point S) (t : S ⊗[K] LimitDual U n p) :
    baseEquiv S L n p ((Y.limit L hd n p).onTest S g t) =
      Y.systemAction L hd n p S g (baseEquiv S L n p t) :=
  Subtype.ext (funext fun m => (Y.projection L hd n p m S g t).symm)

theorem limit_pair (g : G.Point S) (t : S ⊗[K] LimitDual U n p) (m : ℕ)
    (x : S ⊗[K] Piece U m n (-p)) :
    pairing ((coordinate U m n p).baseChange S ((Y.limit L hd n p).onTest S g t)) x =
      pairing ((coordinate U m n p).baseChange S t) ((Y.piece m n (-p)).onTest S g⁻¹ x) := by
  let := piece_finite L m n (-p)
  exact (congrArg (fun t' => pairing t' x) (Y.projection L hd n p m S g t).symm).trans
    (contra_test hd (Y.piece m n (-p)) g _ x)

end
end CharTwo.Canonical.Stage.Tower

