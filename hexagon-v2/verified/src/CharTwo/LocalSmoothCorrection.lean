import CharTwo.SymbolFieldSmooth
import CharTwo.VertexCharacters
import Mathlib.Tactic.Ring

/-!
# A correction ideal for a square-zero thickening

For a surjection p with square-zero kernel the correctable elements
u are those for which some endomorphism over p acts on the kernel by
multiplication by 1-u. They form an ideal. Lifts of mutually inverse
maps of the reduced algebra carry this ideal to itself.
-/

namespace CharTwo.Local.Thickening
noncomputable section
set_option autoImplicit false
variable {K R A P : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing P] [Algebra K P] {p : R →ₐ[K] A}

def Small (p : R →ₐ[K] A) : Prop := ∀ x y, p x = 0 → p y = 0 → x*y = 0

def affine (hz : Small p) (f g h : P →ₐ[K] R)
    (hg : ∀ a, p (g a) = p (f a)) (hh : ∀ a, p (h a) = p (f a)) (u : R) : P →ₐ[K] R where
  toFun a := f a + u * (g a - h a)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp only [map_add];ring
  map_mul' a b := by
    have h₁ := hz (g a - f a) (g b - h b) (by rw [map_sub,hg,sub_self])
      (by rw [map_sub,hg,hh,sub_self])
    have h₂ := hz (g b - f b) (g a - h a) (by rw [map_sub,hg,sub_self])
      (by rw [map_sub,hg,hh,sub_self])
    have h₃ := hz (g a - h a) (g b - h b) (by rw [map_sub,hg,hh,sub_self])
      (by rw [map_sub,hg,hh,sub_self])
    simp only [map_mul]
    calc
      _ = (f a + u*(g a-h a))*(f b + u*(g b-h b)) +
          u*((g a-f a)*(g b-h b)+(g b-f b)*(g a-h a)) -
          (u+u^2)*((g a-h a)*(g b-h b)) := by ring
      _ = _ := by rw [h₁,h₂,h₃];ring
  commutes' c := by rw [f.commutes,g.commutes,h.commutes,sub_self,mul_zero,add_zero]

theorem affine_value (hz : Small p) (f g h : P →ₐ[K] R)
    (hg : ∀ a, p (g a) = p (f a)) (hh : ∀ a, p (h a) = p (f a)) (u : R) (a : P) :
    affine hz f g h hg hh u a = f a + u * (g a - h a) := rfl

theorem affine_mod (hz : Small p) (f g h : P →ₐ[K] R)
    (hg : ∀ a, p (g a) = p (f a)) (hh : ∀ a, p (h a) = p (f a)) (u : R) (a : P) :
    p (affine hz f g h hg hh u a) = p (f a) := by
  rw [affine_value,map_add,map_mul,map_sub,hg,hh,sub_self,mul_zero,add_zero]

def good (hz : Small p) : Ideal R where
  carrier := {u | ∃ g : R →ₐ[K] R, (∀ a, p (g a) = p a) ∧ ∀ a, p a = 0 → g a = (1-u)*a}
  zero_mem' := ⟨AlgHom.id _ _,fun _ => rfl,fun a _ => by rw [AlgHom.id_apply,sub_zero,one_mul]⟩
  add_mem' := by
    rintro u v ⟨g,hg,he⟩ ⟨h,hh,hh'⟩
    let t := AlgHom.id K R
    refine ⟨affine hz g h t (fun a => (hh a).trans (hg a).symm) (fun a => (hg a).symm) 1,
      fun a => (affine_mod _ _ _ _ _ _ _ _).trans (hg a),?_⟩
    intro a ha
    change g a + 1*(h a-a) = _
    rw [he _ ha,hh' _ ha]
    ring
  smul_mem' := by
    rintro u v ⟨g,hg,he⟩
    let t := AlgHom.id K R
    refine ⟨affine hz t g t hg (fun _ => rfl) u,fun a => affine_mod _ _ _ _ _ _ _ _,?_⟩
    intro a ha
    change a + u*(g a-a) = _
    rw [he _ ha,smul_eq_mul]
    ring

theorem transport (hz : Small p) (s t : R →ₐ[K] R) (α β : A →ₐ[K] A)
    (hs : ∀ x, p (s x) = α (p x)) (ht : ∀ x, p (t x) = β (p x))
    (he : ∀ x, α (β x) = x) {u : R} (hu : u ∈ good hz) : s u ∈ good hz := by
  obtain ⟨g,hg,he'⟩ := hu
  have ha (x : R) : p (s (g (t x))) = p x := by rw [hs,hg,ht,he]
  have hb (x : R) : p (s (t x)) = p x := by rw [hs,ht,he]
  let f := s.comp (g.comp t)
  let h := s.comp t
  let r := AlgHom.id K R
  refine ⟨affine hz f r h (fun a => (ha a).symm) (fun a => (hb a).trans (ha a).symm) (1-s u),
    fun a => (affine_mod _ _ _ _ _ _ _ _).trans (ha a),?_⟩
  intro a hx
  have hz' : p (t a) = 0 := by rw [ht,hx,map_zero]
  change s (g (t a)) + (1-s u)*(a-s (t a)) = _
  rw [he' _ hz',map_mul,map_sub,map_one]
  ring

end
end CharTwo.Local.Thickening
