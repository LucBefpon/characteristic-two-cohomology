import CharTwo.VertexOrbitDegree
import CharTwo.SymbolSchemeTorus

/-!
# The grading identity as an equality of morphisms

A product of the universal point of the group and the universal unit
tests the right character identity on all algebras. Laurent separation
in one variable and separation on the group prove that the field-point
test is equivalent.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct SplitMap
set_option autoImplicit false
variable {K A S R : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem separating.laurent {r : ℕ} (hg : G.separating) {x y : Laurent K r ⊗[K] A}
    (h : ∀ (g : G.Point K) (t : TorusPoints K r),
      productMap (eval K t) g.eval x = productMap (eval K t) g.eval y) : x = y := by
  apply hg.tensor
  intro g
  apply laurent_ext
  intro t
  have step (a : Laurent K r ⊗[K] A) :
      eval K t (Bar.FiniteGroup.slice g.eval.toLinearMap a) = productMap (eval K t) g.eval a := by
    induction a using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,productMap_apply_tmul]
      exact mul_comm _ _
  rw [step,step,h]

namespace Flag.Data

/-- Evaluation of the integral cascade cocharacter over a test algebra. -/
def etaAt (d : F.Data) (z : Sˣ) : G.Point S :=
  F.T.splitMap.hom S (fun i => z ^ d.η i)

theorem etaAt_ground (d : F.Data) (z : Kˣ) :
    d.etaAt z = F.T.τ (Lattice.cocharacter d.η z) := by
  rw [etaAt,F.T.splitMap_ground]
  rfl

theorem etaAt_extend (d : F.Data) (f : S →ₐ[K] R) (z : Sˣ) :
    Point.extend f (d.etaAt z) = d.etaAt (Units.map f.toRingHom.toMonoidHom z) := by
  rw [etaAt,etaAt,F.T.splitMap.natural]
  simp only [map_zpow]

def SchemeEtaDegree (d : F.Data) (q : ℕ) (a : A) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (z : Sˣ),
    (g * (d.etaAt z)⁻¹).eval a = (z : S)^(2*q) * g.eval a

theorem etaDegree_test (hd : G.separating) (q : ℕ) (a : A) :
    d.EtaDegree q a ↔ d.SchemeEtaDegree q a := by
  constructor
  · intro h
    let L := Laurent K 1
    let T := L ⊗[K] A
    let p : G.Point T := ⟨includeRight⟩
    let i : L →ₐ[K] T := includeLeft
    let u : Tˣ := Units.map i.toRingHom.toMonoidHom (universal K 1 0)
    let P := p * (d.etaAt u)⁻¹
    have pair {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (t : Fin 1 → Sˣ) :
        productMap (eval K t) g.eval (P.eval a) = (g * (d.etaAt (t 0))⁻¹).eval a ∧
        productMap (eval K t) g.eval ((u : T)^(2*q) * p.eval a) = (t 0 : S)^(2*q) * g.eval a := by
      let e := productMap (eval K t) g.eval
      have hp : Point.extend e p = g := Point.ext (AlgHom.ext (product_right _ _))
      have hu : Units.map e.toRingHom.toMonoidHom u = t 0 := by
        refine Eq.trans ?_ (congrFun (tuple_eval (K := K) t) 0)
        apply Units.ext
        exact product_left (eval K t) g.eval _
      have hu' : e (u : T) = (t 0 : S) := congrArg Units.val hu
      constructor
      · change (Point.extend e (p * (d.etaAt u)⁻¹)).eval a = _
        rw [map_mul,map_inv,hp,etaAt_extend,hu]
      change e ((u : T)^(2*q) * p.eval a) = _
      rw [map_mul,map_pow,hu',←Point.extend_eval,hp]
    have he : P.eval a = (u : T)^(2*q) * p.eval a := by
      apply hd.laurent
      intro g t
      rw [(pair g t).1,(pair g t).2,etaAt_ground]
      exact h g _
    intro S _ _ g z
    obtain ⟨hl,hr⟩ := pair g (fun _ => z)
    exact hl.symm.trans ((congrArg (productMap (eval K (fun _ : Fin 1 => z)) g.eval) he).trans hr)
  intro h g z
  simpa only [etaAt_ground] using h K g z

end Flag.Data
end
end CharTwo.AffineGroup
