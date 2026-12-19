import CharTwo.LocalTorusCell

/-!
# Torus degenerations lie in the dense double coset

If the closure of the torus conjugates of g contains one then the
double coset of g is dense, since both factors contain the torus.
Finite type parametrizations of the two dense double cosets give
a common point, hence equality. In particular the cell contains
every normalizer conjugate of either contracted product.
-/
namespace CharTwo.AffineGroup
open Polynomial CharTwo.Lattice
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {S U : Set (G.Point K)} {g : G.Point K}

theorem Parametrized.singleton (g : G.Point K) : Parametrized ({g} : Set (G.Point K)) := by
  refine ⟨K,inferInstance,inferInstance,inferInstance,g,fun x => ⟨?_,?_⟩⟩
  · rintro rfl
    exact ⟨AlgHom.id _ _,rfl⟩
  · rintro ⟨f,rfl⟩
    exact Point.ext (AlgHom.ext fun a => by
      rw [Point.extend_eval]
      simpa only [Algebra.algebraMap_self_apply] using f.commutes (g.eval a))

theorem Parametrized.meet_ambient [IsAlgClosed K] [IsDomain A] (hs : Parametrized S)
    (hu : Parametrized U) (hd : ∀ a : A, (∀ x ∈ S, x.eval a = 0) → a = 0)
    (he : ∀ a : A, (∀ x ∈ U, x.eval a = 0) → a = 0) : ∃ x ∈ S, x ∈ U := by
  obtain ⟨R,_,_,_,p,hp,ep⟩ := hs.reduced
  obtain ⟨D,_,_,_,q,hq,eq⟩ := hu.reduced
  obtain ⟨f,k,h⟩ := Vertex.common_point p.eval q.eval
    ((injective_iff_map_eq_zero _).mpr (fun a ha => hd _ ((ep _).mp ha)))
    ((injective_iff_map_eq_zero _).mpr (fun a ha => he _ ((eq _).mp ha)))
  have hh : Point.extend f p = Point.extend k q := Point.ext h
  exact ⟨_,hp f,hh.symm ▸ hq k⟩

namespace Torus

variable {r : ℕ} (T : G.Torus r) {η θ : Lattice r}

def Approaches (g : G.Point K) : Prop :=
  ∀ a : A, (∀ t ∈ T.τ.range, (t*g*t⁻¹).eval a = 0) → G.ε a = 0

theorem rising_approaches [Infinite K] (hg : g ∈ T.rising θ) : T.Approaches g := by
  intro a ha
  obtain ⟨p,hp,he⟩ := (show T.Collapses θ g from hg) a
  have hz : p = 0 := by
    apply poly_units_ext
    intro z
    rw [he,T.flow_eq,ha _ ⟨_,rfl⟩,eval_zero]
  rw [← hp,hz,eval_zero]

theorem approaches_conjugate {n : G.Point K}
    (hn : ∀ t, t ∈ T.τ.range ↔ n⁻¹*t*n ∈ T.τ.range) (hg : T.Approaches g) :
    T.Approaches (n*g*n⁻¹) := by
  intro a ha
  rw [← Hom.counit (conjugate n⁻¹) a]
  apply hg
  intro t ht
  have ht' : n*t*n⁻¹ ∈ T.τ.range := (hn _).mpr (by
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one];exact ht)
  rw [← Hom.point_eval,conjugate_at,inv_inv]
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using ha _ ht'

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (hs : T.SelfCentralizing) (hr : T.RegularLine η) (red : G.Reductive)
include hs hr red

theorem cell_of_approaches (hg : T.Approaches g) : g ∈ T.cell η := by
  let := red.domain
  let P := T.half η
  let Q := T.half (-η)
  let D := ((P : Set (G.Point K)) * {g}) * (Q : Set (G.Point K))
  have hd : Parametrized D := ((T.half_closed η).parametrized.mul
    (Parametrized.singleton g)).mul (T.half_closed (-η)).parametrized
  have dense (a : A) (ha : ∀ x ∈ D, x.eval a = 0) : a = 0 := by
    apply (T.cell_directions hs hr red).dense
    rintro _ ⟨p,hp,q,hq,rfl⟩
    let b := G.regularL p⁻¹ (G.regularR q a)
    have he (x : G.Point K) : x.eval b = (p*x*q).eval a := by
      rw [← G.regular_apply]
      unfold b
      rw [G.regular_left,inv_inv,G.regular_right,G.regular_apply]
    have hb : G.ε b = 0 := by
      apply hg
      intro t ht
      rw [he]
      have hm : p*(t*g*t⁻¹)*q = (p*t*g)*(t⁻¹*q) := by simp only [mul_assoc]
      rw [hm]
      exact ha _ ⟨_,⟨_,P.mul_mem hp (T.torus_half _ ht),_,Set.mem_singleton _,rfl⟩,
        _,Q.mul_mem (T.torus_half _ (T.τ.range.inv_mem ht)) hq,rfl⟩
    have hh := he 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,mul_one] at hh
    exact hh.symm.trans hb
  obtain ⟨_,⟨p,hp,q,hq,he⟩,⟨_,⟨x,hx,_,rfl,rfl⟩,y,hy,rfl⟩⟩ := (T.cell_parametrized η).meet_ambient hd
    (fun _ h => (T.cell_directions hs hr red).dense h) dense
  exact ⟨_,P.mul_mem (P.inv_mem hx) hp,_,Q.mul_mem hq (Q.inv_mem hy),by
    dsimp only at he ⊢
    rw [mul_assoc x⁻¹,← mul_assoc p,he]
    simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one]⟩

theorem cell_conjugate {n : G.Point K}
    (hn : ∀ t, t ∈ T.τ.range ↔ n⁻¹*t*n ∈ T.τ.range) (hg : g ∈ T.half θ) :
    n*g*n⁻¹ ∈ T.cell η := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hg
  have ht' : n*t*n⁻¹ ∈ T.τ.range := (hn _).mpr (by
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one];exact ht)
  obtain ⟨p,hp,q,hq,he⟩ := T.cell_of_approaches hs hr red
    (T.approaches_conjugate hn (T.rising_approaches hu))
  exact ⟨_,(T.half η).mul_mem (T.torus_half _ ht') hp,q,hq,by
    dsimp only at he ⊢
    rw [mul_assoc (n*t*n⁻¹),he];simp only [mul_assoc,inv_mul_cancel_left]⟩

end Torus
end
end CharTwo.AffineGroup
