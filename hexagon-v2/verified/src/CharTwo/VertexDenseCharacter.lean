import CharTwo.VertexDensePoints
import CharTwo.VertexCentralCharacter

/-!
# Character test on a dense family of triples

A specialization of a family of products still factors through
two elements of two-power order and one point in the prescribed
closed set, together with the fixed middle factor.
-/

noncomputable section
namespace CharTwo.Vertex

open AffineGroup Family
set_option autoImplicit false

variable {K A I : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] {G : AffineGroup K A}

theorem dense_triples (x y z : I → G.Point K) (v : G.Point K)
    (χ : G.Point K →* K) {T : Set (G.Point K)} (hc : G.Closed T) (ht : ∀ t ∈ T, χ t = 1)
    (hd : ∀ a : A, (∀ i, (x i * y i * v * z i).eval a = 0) → a = 0)
    (hu : ∀ i, ∃ n : ℕ, (x i) ^ (2^n : ℕ) = 1) (hy : ∀ i, y i ∈ T)
    (hw : ∀ i, ∃ n : ℕ, (z i) ^ (2^n : ℕ) = 1) (hv : χ v = 1) (g : G.Point K) :
    χ g = 1 := by
  let S := (pull x).range ⊔ (pull y).range ⊔ (pull z).range
  have : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType _).mp
    (((range_fg (pull x)).sup (range_fg (pull y))).sup (range_fg (pull z)))
  have hx : (pull x).range ≤ S := le_sup_left.trans le_sup_left
  have hY : (pull y).range ≤ S := le_sup_right.trans le_sup_left
  have hz : (pull z).range ≤ S := le_sup_right
  let X := Family.lift x hx
  let Y := Family.lift y hY
  let Z := Family.lift z hz
  let p := X*Y*base S v*Z
  have hb : base K v = v := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  have hp : Function.Injective p.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply hd
    intro i
    have he := congrArg (eval S i) ha
    rw [map_zero,← Point.extend_eval] at he
    simp only [p,map_mul,extend_base,hb,X,Y,Z,eval_lift] at he
    exact he
  apply dense_character hp χ _ g
  intro f
  have hX : χ (Point.extend f X) = 1 := unipotent_character χ
    (Family.unipotent (x := X) (fun i => by unfold X;rw [eval_lift];exact hu i) f)
  have hT : χ (Point.extend f Y) = 1 := ht _ (Family.closed hc
    (x := Y) (fun i => by unfold Y;rw [eval_lift];exact hy i) f)
  have hZ : χ (Point.extend f Z) = 1 := unipotent_character χ
    (Family.unipotent (x := Z) (fun i => by unfold Z;rw [eval_lift];exact hw i) f)
  simp only [p,map_mul,extend_base,hb,hX,hT,hZ,hv,one_mul]

end CharTwo.Vertex
