import PhaseTwo.RegularLiftMaps

/-!
# Regular families of group elements and smooth lifting
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

def Family (v : Ω → A →ₐ[E] E) (i : E →+* R) (f : Ω → Y.Point R) : Prop :=
  ∀ b : B, (fun x => (f x).eval b) ∈ values v i

variable {f g : Ω → Y.Point R}

theorem Family.mul (hf : Family v i f) (hg : Family v i g) : Family v i (f * g) := by
  intro b
  simp only [Pi.mul_apply,Point.mul_eval]
  generalize Y.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add]; exact Subalgebra.add_mem _ ha hb
  | tmul a b => simp only [productMap_apply_tmul]; exact Subalgebra.mul_mem _ (hf _) (hg _)

theorem Family.inv (hf : Family v i f) : Family v i f⁻¹ := by
  intro b
  simp only [Pi.inv_apply,Point.inv_eval]
  exact hf _

theorem Family.project (hf : Family v i f) (π : Y.Hom G) :
    Family v i (fun x => π.point (f x)) := fun c => hf (π.pull c)

theorem Family.reduce (hf : Family v i f) (p : R →ₐ[L] S) :
    Family v (p.toRingHom.comp i) (fun x => Point.extend p (f x)) :=
  fun b => post (hf b) p.toRingHom

theorem Family.precomp {Λ D : Type} [CommRing D] [Algebra E D] {w : Λ → D →ₐ[E] E}
    (hf : Family v i f) (t : Λ → Ω) (ht : ∀ a, ∃ b, ∀ l, v (t l) a = w l b) :
    Family w i (fun l => f (t l)) := fun b => pre (hf b) t ht

def Family.coordinates (hf : Family v i f) : B →ₐ[L] values v i where
  toFun b := ⟨_,hf b⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (f x).eval)
  map_one' := Subtype.ext (funext fun x => map_one (f x).eval)
  map_add' a b := Subtype.ext (funext fun x => map_add (f x).eval a b)
  map_mul' a b := Subtype.ext (funext fun x => map_mul (f x).eval a b)
  commutes' l := Subtype.ext (funext fun x => (f x).eval.commutes l)

def atValue (L : Type) [Field L] [Algebra L R] (v : Ω → A →ₐ[E] E)
    (i : E →+* R) (x : Ω) : values v i →ₐ[L] R where
  toFun z := z.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem family_lift (v : Ω → A →ₐ[E] E) (i : E →+* R) (hs : Y.Smooth)
    {p : R →ₐ[L] S} (hp : Function.Surjective p) (hq : RingHom.ker p ^ 2 = ⊥)
    {u : Ω → Y.Point S} (hu : Family v (p.toRingHom.comp i) u) :
    ∃ f : Ω → Y.Point R, Family v i f ∧ ∀ x, Point.extend p (f x) = u x := by
  have he := change_square v i hq
  rw [sq] at he
  obtain ⟨a,ha⟩ := hs (change v i p) (change_surjective v i hp)
    (fun _ _ hx hy => Ideal.mem_bot.mp (he.le (Ideal.mul_mem_mul
      (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)))) hu.coordinates
  refine ⟨fun x => ⟨(atValue L v i x).comp a⟩,fun b => (a b).property,fun x => ?_⟩
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact congrArg (fun z : values v (p.toRingHom.comp i) => z.val x) (DFunLike.congr_fun ha b)

end
end PhaseTwo.RegularLift
