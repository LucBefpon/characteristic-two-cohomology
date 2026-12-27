import PhaseTwo.ManuscriptIntervalPush

/-! # Corollary 9.4. Naturality of the graph and of partial squaring -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open PhaseTwo.Residual PhaseTwo.Residual.OpenProduct
open PhaseTwo.Chart (poly_ext)
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 85000

variable {K A B C D ι : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

theorem push_invariant (ι : Type) (p q : ℕ) {i : A →ₐ[K] B} {j : C →ₐ[K] D}
    {f : A →ₐ[K] C} {g : B →ₐ[K] D} (he : j.comp f = g.comp i) :
    (invariantMap ι p q j).comp (push ι p q f) =
      (push ι p q g).comp (invariantMap ι p q i) := by
  apply OpenProduct.ext
  · rw [AlgHom.comp_assoc,AlgHom.comp_assoc,push_base,invariantMap_base,
      ← AlgHom.comp_assoc,← AlgHom.comp_assoc,invariantMap_base,push_base,
      AlgHom.comp_assoc,AlgHom.comp_assoc,he]
  · intro t
    rw [AlgHom.comp_apply,AlgHom.comp_apply,push_outer,invariantMap_outer,invariantMap_outer,
      map_pow,push_outer]
  · intro t
    have ha (a : C →ₐ[K] D) :
        invariantMap ι p q a (ta K ι p q C t).val = (ta K ι p q D t).val^2 :=
      (congrArg Units.val (invariantMap_ta ι p q a t)).trans (Units.val_pow_eq_pow_val _ _)
    have hb : invariantMap ι p q i (ta K ι p q A t).val = (ta K ι p q B t).val^2 :=
      (congrArg Units.val (invariantMap_ta ι p q i t)).trans (Units.val_pow_eq_pow_val _ _)
    have hf : push ι p q f (ta K ι p q A t).val = (ta K ι p q C t).val :=
      congrArg Units.val (push_ta ι p q f t)
    have hg : push ι p q g (ta K ι p q B t).val = (ta K ι p q D t).val :=
      congrArg Units.val (push_ta ι p q g t)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hf,hb,ha,map_pow,hg]
  intro t
  exact (congrArg (invariantMap ι p q j) (show push ι p q f (tb K ι p q A t).val =
    (tb K ι p q C t).val from congrArg Units.val (push_tb ι p q f t))).trans
    ((congrArg Units.val (invariantMap_tb ι p q j t)).trans
      ((congrArg (push ι p q g) (show invariantMap ι p q i (tb K ι p q A t).val =
          (tb K ι p q B t).val from congrArg Units.val (invariantMap_tb ι p q i t))).trans
        (congrArg Units.val (push_tb ι p q g t))).symm)

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry PhaseTwo.Chart

variable [Infinite K] {G : AffineGroup K A} {N : AffineGroup K B} {F : G.Flag}
    {w : F.P ≃ₗ[ℤ] F.P} {s r : ℕ}
    {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

theorem push_graph (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (θ : N.Hom N)
    (V : Motion G ι) (j : N.Hom G) (n : G.Point K)
    {e : Hull.Coord (fixed θ) →ₐ[K] C} {e' : Hull.Coord (fixed θ) →ₐ[K] D}
    {f : C →ₐ[K] D} (hf : f.comp e = e') :
    (push ι (a_w w) (s-a_w w) f).comp (c.graphValue U θ e V j n).eval =
      (c.graphValue U θ e' V j n).eval := by
  let a := a_w w
  let b := s-a_w w
  have ho : push ι a b f ∘ OpenProduct.outer K ι a b C = OpenProduct.outer K ι a b D :=
    funext (push_outer ι a b f)
  change (Point.extend (push ι a b f) (c.graphValue U θ e V j n)).eval = _
  rw [CocharacterForm.graphValue,extend_chart,ho,push,c.chartValue_at,
    AlgHom.comp_assoc,hf]
  rfl

end
end PhaseTwo.ManuscriptInterval
