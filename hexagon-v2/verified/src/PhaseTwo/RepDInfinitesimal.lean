import PhaseTwo.RepTorus
import CharTwo.SymbolSchemeTorus
import PhaseTwo.RepDFinite

/-!
# The centralizer of a torus over a square-zero ideal

A point reducing to the identity gives a Lie vector after pairing the
square-zero displacement with any scalar functional. Commuting with
the torus puts every such vector in the toral Lie algebra.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {x : G.Point R}

def TorusCommutes (T : G.Torus r) (x : G.Point R) : Prop :=
  ∀ t, x * base R (T.τ t) = base R (T.τ t) * x

theorem TorusCommutes.extend (h : TorusCommutes T x) (z : R →ₐ[K] S) :
    TorusCommutes T (Point.extend z x) := by
  intro t
  simpa only [map_mul,extend_base] using congrArg (Point.extend z) (h t)

theorem TorusCommutes.conjugates (h : TorusCommutes T x) (t : TorusPoints K r) :
    (conjugate (T.τ t)⁻¹).point x = x := by
  rw [conjugate_point,base_inv,inv_inv,← h,mul_inv_cancel_right]

def displacement (x : G.Point R) : A →ₗ[K] R :=
  x.eval.toLinearMap - (1 : G.Point R).eval.toLinearMap

theorem displacement_mul {z : R →ₐ[K] S} (hn : (RingHom.ker z)^2 = ⊥)
    (hx : Point.extend z x = 1) (a b : A) :
    displacement x (a*b) = G.ε a • displacement x b + G.ε b • displacement x a := by
  have hk (c : A) : displacement x c ∈ RingHom.ker z := by
    change z (x.eval c - (1 : G.Point R).eval c) = 0
    rw [map_sub,← Point.extend_eval,← Point.extend_eval,hx,map_one,sub_self]
  have hz : displacement x a * displacement x b = 0 := by
    have h := Ideal.mul_mem_mul (hk a) (hk b)
    rw [← sq,hn,Ideal.mem_bot] at h
    exact h
  simp only [displacement,LinearMap.sub_apply,AlgHom.toLinearMap_apply,Point.one_eval,
    map_mul,Algebra.smul_def] at hz ⊢
  linear_combination hz

theorem torus_inf (ht : T.SelfCentralizing) (hc : TorusCommutes T x)
    {z : R →ₐ[K] S} (hn : (RingHom.ker z)^2 = ⊥) (hx : Point.extend z x = 1) :
    InSubgroup T.τ.range x := by
  intro a ha
  by_contra hz
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hz
  let u := Dual.ofLin G (l.comp (displacement x))
  have hu : u ∈ G.lie := by
    intro b c
    change l (displacement x (b*c)) = G.ε b * l (displacement x c) + G.ε c * l (displacement x b)
    rw [displacement_mul hn hx,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  let v : G.lie := ⟨u,hu⟩
  have hw : T.Weight 0 v := by
    intro t
    rw [Lattice.character_zero,Units.val_one,one_smul]
    apply Subtype.ext
    apply Dual.ext
    intro b
    let g := conjugate (T.τ t)⁻¹
    change l (x.eval (g.pull b) - (1 : G.Point R).eval (g.pull b)) =
      l (x.eval b - (1 : G.Point R).eval b)
    rw [← Hom.point_eval,← Hom.point_eval,map_one,show g.point x = x from hc.conjugates t]
  have h := ht v hw a ha
  change l (x.eval a - (1 : G.Point R).eval a) = 0 at h
  rw [InSubgroup.one T.τ.range R a ha,sub_zero] at h
  exact hl h

end PhaseTwo.Rep
