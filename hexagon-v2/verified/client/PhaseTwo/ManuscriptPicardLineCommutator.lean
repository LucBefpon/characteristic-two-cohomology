import PhaseTwo.ManuscriptPicardLineSolvable

/-!
# The commutator group acts trivially on functions fixed by p-elements

Apply the invariant-function criterion twice to the commutator pairing,
first in the first variable with the second in a Borel, then on all pairs.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

open scoped commutatorElement

def kernel (G : AffineGroup K A) (a : A) : Subgroup (G.Point K) where
  carrier := {x | ∀ g k : G.Point K, (g*x*k).eval a = (g*k).eval a}
  one_mem' := by intro g k; rw [mul_one]
  mul_mem' := by
    intro x y hx hy g k
    rw [←mul_assoc,hy,hx]
  inv_mem' := by
    intro x hx g k
    have hh := hx (g*x⁻¹) k
    symm
    rwa [inv_mul_cancel_right] at hh

theorem kernel_mem {x : G.Point K} (hx : x ∈ kernel G a) (g k : G.Point K) :
    (g*x*k).eval a = (g*k).eval a := hx g k

theorem Epimorphic.swap {S : Subgroup (G.Point K)} (h : Epimorphic S) (x : G.Point K)
    (hs : ∀ b ∈ S, ⁅b,x⁆ ∈ kernel G a) (y : G.Point K) : ⁅y,x⁆ ∈ kernel G a := by
  intro g k
  let z := base A g * ⁅G.generic,base A x⁆ * base A k
  have hz (r : G.Point K) : r.eval (z.eval a) = (g*⁅r,x⁆*k).eval a := by
    rw [← Point.extend_eval]
    simp only [z,map_mul,map_commutatorElement,extend_base,extend_generic]
    rfl
  have hf : Fixed S (z.eval a) := by
    intro r b hb
    rw [hz,hz,commutatorElement_mul_left_eq_conj_mul]
    have hh := kernel_mem (hs _ hb) (g*r) (r⁻¹*⁅r,x⁆*k)
    simpa only [mul_assoc,mul_inv_cancel_left] using hh
  obtain ⟨c,hc⟩ := h _ hf
  have hh := hz 1
  rw [commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel,mul_one,hc,
    AlgHom.commutes,Algebra.algebraMap_self_apply] at hh
  rw [← hz,hc,AlgHom.commutes,Algebra.algebraMap_self_apply,hh]

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

theorem commutator_le [Fact p.Prime] [CharP K p]
    (ha : ∀ x : G.Point K, Power p x → x ∈ kernel G a) :
    _root_.commutator (G.Point K) ≤ kernel G a := by
  obtain ⟨S,hs,h⟩ := subgroup p G
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply h.swap
  intro b hb
  rw [←commutatorElement_inv]
  exact (kernel G a).inv_mem (h.swap b (fun c hc => ha _ (comm_power p hs c b hc hb)) y)

theorem power_invariants [Fact p.Prime] [CharP K p] (hp : _root_.commutator (G.Point K) = ⊤)
    (ha : ∀ g : G.Point K, ∀ x, Power p x → (x*g).eval a = g.eval a) :
    ∀ x : G.Point K, x.eval a = G.ε a := by
  have he : _root_.commutator (G.Point K) ≤ kernel G a := by
    apply commutator_le (p := p)
    intro x hx g k
    simpa only [mul_assoc,inv_mul_cancel_left] using ha (g*k) _ (hx.conjugate g)
  rw [hp] at he
  intro x
  simpa only [one_mul,mul_one,Point.one_eval,Algebra.algebraMap_self_apply]
    using kernel_mem (he (Subgroup.mem_top x)) 1 1

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
