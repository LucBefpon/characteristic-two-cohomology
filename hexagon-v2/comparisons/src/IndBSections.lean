import IndBQuotient
import CharTwo.AffineAction
import Mathlib.Algebra.Module.TransferInstance

/-!
Global sections over an arbitrary test algebra are natural right inverses
of the bundle projection. The frame coordinate is constructed from that
condition. Regularity follows by evaluation on the universal test.
-/
noncomputable section
namespace IndB
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} {D : AffineGroup K B} {j : D.Hom G}
  (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

/-- A global section of G ×ᴰ A¹ → G/D after base change to R. -/
structure H0 (R : Type) [CommRing R] [Algebra K R] where
  morphism : Presentation.Arrow (cosets hj) (bundle hj χ) R
  section_eq : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (q : FlagSpace hj S), π hj χ (morphism.app f q) = q

namespace H0
variable {hj χ} (s : H0 hj χ R)

/-- The coordinate with respect to a chosen lift g of the flag. -/
def value (f : R →ₐ[K] S) (g : G.Point S) : S :=
  (trivialize hj χ g _ (s.section_eq f (flag hj g))).exists.choose

theorem in_frame (f : R →ₐ[K] S) (g : G.Point S) :
    s.morphism.app f (flag hj g) = frame hj χ g (s.value f g) :=
  (trivialize hj χ g _ (s.section_eq f (flag hj g))).exists.choose_spec

theorem natural (f : R →ₐ[K] S) (u : S →ₐ[K] T) (g : G.Point S) :
    u (s.value f g) = s.value (u.comp f) (Point.extend u g) := by
  apply frame_injective hj χ (Point.extend u g)
  rw [←frame_res,←s.in_frame,s.morphism.natural,flag_res,s.in_frame]

theorem change (f : R →ₐ[K] S) (g : G.Point S) (b : D.Point S) :
    s.value f (g * (j.point b)⁻¹) = (χ.hom S b : S) * s.value f g := by
  apply frame_injective hj χ (g * (j.point b)⁻¹)
  have h := (flag_eq hj g (g * (j.point b)⁻¹)).mpr ⟨b,rfl⟩
  rw [change_frame,←s.in_frame,←s.in_frame,h]

theorem right (f : R →ₐ[K] S) (g : G.Point S) (b : D.Point S) :
    s.value f (g * j.point b) = (↑((χ.hom S b)⁻¹) : S) * s.value f g := by
  simpa only [map_inv,inv_inv] using s.change f g b⁻¹

theorem ext {s t : H0 hj χ R}
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
      s.value f g = t.value f g) : s = t := by
  have e : s.morphism = t.morphism := by
    apply Presentation.Arrow.ext
    intro S _ _ f x
    exact (s.in_frame f x).trans ((congrArg (frame hj χ x) (h f x)).trans (t.in_frame f x).symm)
  cases s
  cases t
  cases e
  rfl

def restrict (i : R →ₐ[K] S) : H0 hj χ S where
  morphism := {
    app := fun f => s.morphism.app (f.comp i)
    natural := fun f u q => s.morphism.natural (f.comp i) u q }
  section_eq f q := s.section_eq (f.comp i) q

theorem restrict_value (i : R →ₐ[K] S) (f : S →ₐ[K] T) (g : G.Point T) :
    (s.restrict i).value f g = s.value (f.comp i) g := by
  apply frame_injective hj χ g
  rw [←in_frame,←in_frame]
  rfl

variable (hj χ)

/-- Descent constructs a section on all flags, including nonsplit ones. -/
def ofRule (a : Presentation.Rule (cosets hj) (bundle hj χ) R)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
      (a.run f g).1 = g) : H0 hj χ R where
  morphism := a.descend
  section_eq := by
    intro S _ _ f q
    obtain ⟨T,_,_,u,hu,x,hx⟩ := q.represented
    apply Presentation.Space.res_injective hu
    change (π hj χ _).res u = q.res u
    rw [π_res,Presentation.Arrow.natural,hx,a.descend_proj]
    change π hj χ (frame hj χ (a.run _ x).1 (a.run _ x).2) = flag hj x
    exact (π_frame hj χ _ _).trans (congrArg (flag hj) (h (u.comp f) x))

theorem ofRule_value (a : Presentation.Rule (cosets hj) (bundle hj χ) R)
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
      (a.run f g).1 = g) (f : R →ₐ[K] S) (g : G.Point S) :
    (ofRule hj χ a h).value f g = (a.run f g).2 := by
  apply frame_injective hj χ g
  rw [←in_frame]
  exact (a.descend_proj f g).trans
    (congrArg (fun u => frame hj χ u (a.run f g).2) (h f g))

/-- The transformation law suffices. No regular function is postulated. -/
def build
    (v : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → G.Point S → S)
    (hv : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S)
      (b : D.Point S), v f (g * (j.point b)⁻¹) = (χ.hom S b : S) * v f g)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (f : R →ₐ[K] S) (u : S →ₐ[K] T) (g : G.Point S),
      u (v f g) = v (u.comp f) (Point.extend u g)) : H0 hj χ R :=
  ofRule hj χ {
    run := fun f g => (g,v f g)
    respects := by
      rintro S _ _ f g _ ⟨b,rfl⟩
      exact ⟨b,rfl,hv f g b⟩
    natural := fun f u g => Prod.ext rfl (hn f u g) }
    (fun _ _ => rfl)

theorem build_value
    (v : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → G.Point S → S)
    (hv hn) (f : R →ₐ[K] S) (g : G.Point S) :
    (build hj χ v hv hn).value f g = v f g := by
  unfold build
  rw [ofRule_value]
  intro U _ _ i x
  rfl

end H0

/-- The test formula for the regular function represented by a tensor. -/
def eval (f : R →ₐ[K] S) (g : G.Point S) (x : R ⊗[K] A) : S :=
  productMap f g.eval x

theorem eval_tmul (f : R →ₐ[K] S) (g : G.Point S) (r : R) (a : A) :
    eval f g (r ⊗ₜ[K] a) = f r * g.eval a := productMap_apply_tmul _ _ _ _

theorem eval_smul (f : R →ₐ[K] S) (g : G.Point S) (r : R) (x : R ⊗[K] A) :
    eval f g (r • x) = f r * eval f g x := by
  rw [eval,Algebra.smul_def,map_mul]
  exact congrArg (· * eval f g x) (product_left f g.eval r)

theorem eval_generic (x : R ⊗[K] A) :
    eval (includeLeft : R →ₐ[K] R ⊗[K] A) (G.input R) x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => unfold eval at *; rw [map_add,hx,hy]
  | tmul r a =>
    rw [eval_tmul]
    change (r ⊗ₜ[K] (1 : A)) * ((1 : R) ⊗ₜ[K] a) = _
    rw [tmul_mul_tmul,mul_one,one_mul]

/-- An intermediate submodule of regular functions on the actual G over R. -/
def covariant (j : D.Hom G) (χ : D.NaturalCharacter) (R : Type)
    [CommRing R] [Algebra K R] : Submodule R (R ⊗[K] A) where
  carrier := {x | ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (g : G.Point S) (b : D.Point S),
    eval f (g * (j.point b)⁻¹) x = (χ.hom S b : S) * eval f g x}
  zero_mem' := fun _ _ _ => by unfold eval; rw [map_zero,map_zero,mul_zero]
  add_mem' := by
    intro x y hx hy S _ _ f g b
    unfold eval at *
    rw [map_add,map_add,hx f g b,hy f g b,mul_add]
  smul_mem' := by
    intro r x hx S _ _ f g b
    rw [eval_smul,eval_smul,hx f g b,mul_left_comm]

namespace H0
variable {hj χ} (s : H0 hj χ R)

def coordinate : R ⊗[K] A := s.value includeLeft (G.input R)

/-- Yoneda on the generic pair. -/
theorem eval_coordinate (f : R →ₐ[K] S) (g : G.Point S) :
    eval f g s.coordinate = s.value f g := by
  let u := productMap f g.eval
  have h₁ : u.comp (includeLeft : R →ₐ[K] R ⊗[K] A) = f :=
    AlgHom.ext (product_left f g.eval)
  have h₂ : Point.extend u (G.input R) = g := Point.ext (AlgHom.ext (product_right f g.eval))
  exact (s.natural includeLeft u (G.input R)).trans (by rw [h₁,h₂])

theorem mem_coordinate : s.coordinate ∈ covariant j χ R := by
  intro S _ _ f g b
  rw [s.eval_coordinate,s.eval_coordinate,s.change]

variable (hj χ)

def ofCoordinate (x : covariant j χ R) : H0 hj χ R :=
  build hj χ (fun f g => eval f g x.val) x.property
    (fun f u g => product_apply f g.eval u x.val)

theorem ofCoordinate_value (x : covariant j χ R) (f : R →ₐ[K] S) (g : G.Point S) :
    (ofCoordinate hj χ x).value f g = eval f g x.val :=
  build_value hj χ _ _ _ f g

theorem coordinate_ofCoordinate (x : covariant j χ R) :
    (ofCoordinate hj χ x).coordinate = x.val := by
  unfold coordinate
  rw [ofCoordinate_value,eval_generic]

def regular (R : Type) [CommRing R] [Algebra K R] : H0 hj χ R ≃ covariant j χ R where
  toFun s := ⟨s.coordinate,s.mem_coordinate⟩
  invFun := ofCoordinate hj χ
  left_inv s := by
    apply ext
    intro S _ _ f g
    exact (ofCoordinate_value hj χ _ f g).trans (s.eval_coordinate f g)
  right_inv x := Subtype.ext (coordinate_ofCoordinate hj χ x)

instance : AddCommGroup (H0 hj χ R) := (regular hj χ R).addCommGroup

def regularAdd (R : Type) [CommRing R] [Algebra K R] : H0 hj χ R ≃+ covariant j χ R where
  toEquiv := regular hj χ R
  map_add' _ _ := (regular hj χ R).apply_symm_apply _

instance : Module R (H0 hj χ R) := (regularAdd hj χ R).module R

def regularLinear (R : Type) [CommRing R] [Algebra K R] :
    H0 hj χ R ≃ₗ[R] covariant j χ R := (regularAdd hj χ R).linearEquiv R

variable {hj χ}

theorem linear_eval (f : R →ₐ[K] S) (g : G.Point S) :
    eval f g (regularLinear hj χ R s).val = s.value f g := s.eval_coordinate f g

theorem value_add (t : H0 hj χ R) (f : R →ₐ[K] S) (g : G.Point S) :
    (s+t).value f g = s.value f g + t.value f g := by
  rw [←linear_eval,←linear_eval,←linear_eval,map_add]
  exact map_add (productMap f g.eval) _ _

theorem value_smul (r : R) (f : R →ₐ[K] S) (g : G.Point S) :
    (r • s).value f g = f r * s.value f g := by
  rw [←linear_eval,←linear_eval,map_smul]
  exact eval_smul f g r _

end H0

#print axioms H0.right
#print axioms H0.regularLinear
#print axioms H0.value_add
#print axioms H0.value_smul

end IndB
