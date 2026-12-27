import PhaseTwo.ABComplementChange

/-! # Detecting a universal polynomial path by its values on the ground field -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}


variable {p : G.Point K[X]}

theorem value_punctured [Infinite K] (h : ∀ z : Kˣ,
    Point.extend (atValue (AlgHom.id K K) z) p = start ρ z x)
    (f : K →ₐ[K] R) (z : Rˣ) :
    Point.extend (atValue f z) p = start ρ z (Point.extend f x) := by
  let D := SplitMap.Laurent K 1
  let k := Algebra.ofId K D
  let u := SplitMap.universal K 1 0
  have he : Point.extend (atValue k u) p = start ρ u (Point.extend k x) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply SplitMap.laurent_ext
    intro t
    let e := SplitMap.eval K t
    have ht : Units.map e.toRingHom.toMonoidHom u = t 0 :=
      congrFun (SplitMap.tuple_eval (K := K) t) 0
    have hx : Point.extend e (Point.extend (atValue k u) p) =
        Point.extend e (start ρ u (Point.extend k x)) := by
      rw [value_extend,extend_start,ht,show e (u : D) = t 0 from congrArg Units.val ht]
      change Point.extend (atValue (e.comp k) _) p = start ρ _ (Point.extend (e.comp k) x)
      rw [show e.comp k = AlgHom.id K K from Subsingleton.elim _ _]
      exact h _
    exact congrArg (fun y => y.eval a) hx
  let e := SplitMap.eval K (fun _ : Fin 1 => z)
  have ht : Units.map e.toRingHom.toMonoidHom u = z :=
    congrFun (SplitMap.tuple_eval (K := K) (fun _ : Fin 1 => z)) 0
  have hh := congrArg (Point.extend e) he
  rw [value_extend,extend_start,ht,show e (u : D) = z from congrArg Units.val ht] at hh
  rw [show f = e.comp k from Subsingleton.elim _ _]
  exact hh

theorem path_ground [Infinite K] (h₀ : Point.extend (atValue (AlgHom.id K K) 0) p = y)
    (h : ∀ z : Kˣ, Point.extend (atValue (AlgHom.id K K) z) p = start ρ z x) :
    Path ρ x y p := by
  intro R _ _ f
  constructor
  · intro hf
    have he := congrArg (Point.extend (f.comp CAlgHom)) h₀
    rw [value_extend,map_zero] at he
    have hs := value_congr f ((f.comp CAlgHom).comp (AlgHom.id K K)) 0 (fun _ => rfl) hf
    rw [← hs] at he
    exact he
  intro z hz
  have he := value_punctured h (f.comp CAlgHom) z
  rw [← value_congr f (f.comp CAlgHom) (z : R) (fun _ => rfl) hz] at he
  exact he

end
end PhaseTwo.ABComplement
