import CharTwo.SymbolWeylFinite
import CharTwo.SymbolBorelTransport
import CharTwo.CascadeGauss

/-!
# The integral action of any element normalizing a torus

Pullbacks by conjugation are regular multiplicative characters. They
therefore give a linear endomorphism of the full integral character
lattice. Conjugation by the inverse element gives its inverse.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {g k : G.Point K}

namespace Torus
variable {T : G.Torus r} {w v : Module.End ℤ (Lattice r)}

def Realizes (T : G.Torus r) (g : G.Point K) (w : Module.End ℤ (Lattice r)) : Prop :=
  ∀ t, ∃ u, g⁻¹*T.τ t*g = T.τ u ∧ ∀ a, character (w a) t = character a u

theorem Realizes.one (T : G.Torus r) : T.Realizes 1 1 :=
  fun t => ⟨t,by rw [inv_one,one_mul,mul_one],fun _ => rfl⟩

theorem Realizes.mul (hg : T.Realizes g w) (hk : T.Realizes k v) :
    T.Realizes (g*k) (w*v) := by
  intro t
  obtain ⟨u,hu,he⟩ := hg t
  obtain ⟨p,hp,hf⟩ := hk u
  refine ⟨p,?_,fun a => (he (v a)).trans (hf a)⟩
  rw [← hp,← hu,mul_inv_rev]
  simp only [mul_assoc]

theorem Realizes.unique [Infinite K] (h : T.Realizes g w) (h' : T.Realizes g v) : w = v := by
  apply LinearMap.ext
  intro a
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  obtain ⟨u,hu,he⟩ := h t
  obtain ⟨p,hp,hf⟩ := h' t
  have heq := T.injective (hu.symm.trans hp)
  rw [he,hf,heq] at ht
  exact ht rfl

variable [Infinite K]

theorem pull_characters (T : G.Torus r)
    (hg : ∀ t, g⁻¹*T.τ t*g ∈ T.τ.range) : ∃ w, T.Realizes g w := by
  choose u hu using fun t => MonoidHom.mem_range.mp (hg t)
  have hm (t s) : u (t*s) = u t * u s := by
    apply T.injective
    rw [map_mul,hu,hu,hu,map_mul]
    simp only [mul_assoc,mul_inv_cancel_left]
  have h1 : u 1 = 1 := T.injective (by rw [hu,map_one,mul_one,inv_mul_cancel])
  let q (a : Lattice r) : TorusPoints K r →* Kˣ :=
    ⟨⟨fun t => character a (u t),by rw [h1,character_one]⟩,
      fun t s => by dsimp only; rw [hm,character_mul]⟩
  have hr (a : Lattice r) : ∃ b : A, ∀ t, (T.τ t).eval b = (q a t : K) := by
    obtain ⟨b,hb⟩ := T.character_regular a
    refine ⟨(conjugate g).pull b,fun t => ?_⟩
    rw [← Hom.point_eval,conjugate_at,← hu,hb]
    rfl
  choose w hw using fun a => (T.characters (q a) (hr a)).exists
  have he (a t) : character (w a) t = character a (u t) := (hw a t).symm
  let f : Module.End ℤ (Lattice r) := {
    toFun := w
    map_add' := by
      intro a b
      by_contra hn
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
      exact ht (by rw [he,character_add,character_add,he,he])
    map_smul' := by
      intro c a
      change w (c • a) = c • w a
      by_contra hn
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
      exact ht (by rw [he,character_smul,character_smul,he]) }
  exact ⟨f,fun t => ⟨u t,(hu t).symm,fun a => he a t⟩⟩

theorem normalizer_action (T : G.Torus r)
    (hg : ∀ x, x ∈ T.τ.range ↔ g⁻¹*x*g ∈ T.τ.range) :
    ∃ w : Lattice r ≃ₗ[ℤ] Lattice r, T.Realizes g w.toLinearMap ∧
      T.Realizes g⁻¹ w.symm.toLinearMap := by
  obtain ⟨w,hw⟩ := T.pull_characters (g := g) (fun t => (hg _).mp ⟨t,rfl⟩)
  obtain ⟨v,hv⟩ := T.pull_characters (g := g⁻¹) (fun t => (hg _).mpr (by
    rw [inv_inv]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    exact ⟨t,rfl⟩))
  have h1 := hv.mul hw
  have h2 := hw.mul hv
  rw [inv_mul_cancel] at h1
  rw [mul_inv_cancel] at h2
  exact ⟨LinearEquiv.ofLinearMap w v (h2.unique (Realizes.one T)) (h1.unique (Realizes.one T)),hw,hv⟩

end Torus

theorem Flag.normalizer_action [Infinite K] (F : G.Flag)
    (hg : ∀ x, x ∈ F.T.τ.range ↔ g⁻¹*x*g ∈ F.T.τ.range) :
    ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements g w.toLinearMap ∧ F.Implements g⁻¹ w.symm.toLinearMap :=
  F.T.normalizer_action hg

end
end CharTwo.AffineGroup
