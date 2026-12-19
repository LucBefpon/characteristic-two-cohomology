import CharTwo.VertexGradedComparison
import CharTwo.CanonicalAction

/-!
# Semilinear lifts of an action to a graded resolution

A lift for one group element only needs to commute with the
differential and extend the given action on the augmented ring.
No inverse on the chosen resolution or compatibility among the
lifts is required. Comparison with coinduction supplies existence.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K C} {X : G.AlgebraAction R} {U : IndexedAlgebra K R ℤ}
    (h : Graded U X) (g : G.Point K)

namespace Graded

def scalar (h : Graded U X) (g : G.Point K) (i : ℤ) : Module.End K (U.space i) :=
  LinearMap.restrict (X.act g).toLinearMap (h g i)

theorem scalar_inverse (i : ℤ) (a : U.space i) :
    h.scalar g i (h.scalar g⁻¹ i a) = a := Subtype.ext (act_inv_apply X g a.val)

def onPart (h : Graded U X) (g : G.Point K) (n : ℕ) (j : ℤ) :
    Module.End K ((cochains U n).part j) :=
  LinearMap.restrict (action X g n) fun _ hx => h.homogeneous_act g hx

theorem onPart_smul (n : ℕ) {i j : ℤ} (a : U.space i) (x : (cochains U n).part j) :
    h.onPart g n (i+j) ((cochains U n).scale a j x) =
      (cochains U n).scale (h.scalar g i a) j (h.onPart g n j x) :=
  Subtype.ext (action_smul X g n a.val x.val)

theorem onPart_d (n : ℕ) (j : ℤ) (x : (cochains U n).part j) :
    h.onPart g (n+1) j ((cochainD U n).app j x) =
      (cochainD U n).app j (h.onPart g n j x) := Subtype.ext (action_d X g n x.val)

theorem onPart_inverse (n : ℕ) (j : ℤ) (x : (cochains U n).part j) :
    h.onPart g n j (h.onPart g⁻¹ n j x) = x := Subtype.ext (by
  change action X g n (action X g⁻¹ n x.val) = x.val
  rw [←action_mul,mul_inv_cancel,action_one])

end Graded

namespace Resolution

structure ActionLift (A : Resolution U) (e : (A.obj 0).Iso (cochains U 0))
    (h : Graded U X) (g : G.Point K) where
  app : ∀ n j, Module.End K ((A.obj n).part j)
  smul : ∀ n {i j : ℤ} (a : U.space i) (x : (A.obj n).part j),
    app n (i+j) ((A.obj n).scale a j x) = (A.obj n).scale (h.scalar g i a) j (app n j x)
  commute : ∀ n j x, app (n+1) j ((A.d n).app j x) = (A.d n).app j (app n j x)
  start : ∀ j x, e.forward.app j (app 0 j x) = h.onPart g 0 j (e.forward.app j x)

variable {h g} {A : Resolution U} {e : (A.obj 0).Iso (cochains U 0)}

namespace ActionLift

variable (u : A.ActionLift e h g)

theorem killed (n m : ℕ) {j : ℤ} (x : (A.obj n).part j) (hx : (A.obj n).Killed m x.val) :
    (A.obj n).Killed m (u.app n j x).val := by
  induction m generalizing j with
  | zero =>
    rw [Pieces.killed_zero] at hx
    rw [Pieces.killed_zero,show x = 0 from Subtype.ext hx,map_zero]
    rfl
  | succ m ih =>
    rw [Pieces.killed_succ] at hx ⊢
    intro i hi a ha
    let b := h.scalar g⁻¹ i ⟨a,ha⟩
    have hb := ih ((A.obj n).scale b j x) (hx i hi b b.property)
    rw [u.smul,show h.scalar g i b = ⟨a,ha⟩ from h.scalar_inverse g i _] at hb
    exact hb

def onCycles (n : ℕ) (j : ℤ) : Module.End K (A.cycles n j) :=
  LinearMap.restrict (u.app (n+1) j) fun x hx => A.mem_cycles.mpr (by
    obtain ⟨⟨m,hm⟩,he⟩ := A.mem_cycles.mp hx
    exact ⟨⟨m,u.killed (n+1) m x hm⟩,by rw [←u.commute,he,map_zero]⟩)

variable [CharP K 2] {L : Internal U}

def conjugate (f : Chain A L.resolution) : Chain A L.resolution where
  map n := {
    app j := (h.onPart g⁻¹ n j).comp (((f.map n).app j).comp (u.app n j))
    commute := by
      intro i j a x
      simp only [LinearMap.comp_apply,u.smul,(f.map n).commute]
      rw [h.onPart_smul]
      have he : h.scalar g⁻¹ i (h.scalar g i a) = a := by
        simpa only [inv_inv] using h.scalar_inverse g⁻¹ i a
      rw [he]
      }
  commute := by
    intro n j x
    simp only [LinearMap.comp_apply,u.commute,←f.commute]
    exact (h.onPart_d _ _ _ _).symm

theorem conjugate_start (f : Chain A L.resolution)
    (hf : ∀ j x, (f.map 0).app j x = e.forward.app j x) (j : ℤ) (x : (A.obj 0).part j) :
    ((u.conjugate f).map 0).app j x = e.forward.app j x := by
  change h.onPart g⁻¹ 0 j ((f.map 0).app j _) = _
  rw [hf,u.start]
  simpa only [inv_inv] using h.onPart_inverse g⁻¹ 0 j (e.forward.app j x)

end ActionLift

variable [CharP K 2]

def actionLift (A : Resolution U) (L : Internal U) (e : (A.obj 0).Iso (cochains U 0))
    (h : Graded U X) (g : G.Point K) : A.ActionLift e h g :=
  let f := lift (A := A) (B := L.resolution) e.forward
  let b := lift (A := L.resolution) (B := A) e.reverse
  {
    app n j := ((b.map n).app j).comp ((h.onPart g n j).comp ((f.map n).app j))
    smul := by
      intro n i j a x
      simp only [LinearMap.comp_apply,(f.map n).commute]
      rw [h.onPart_smul]
      exact (b.map n).commute _ _
    commute := by
      intro n j x
      simp only [LinearMap.comp_apply,←f.commute]
      rw [h.onPart_d]
      exact (b.commute _ _ _).symm
    start := fun j x => e.right j _ }

end Resolution
end CharTwo.Canonical
