import PhaseTwo.NormalOrbitConjugate

/-! # The successive quotients of both normalized coordinate rings over the ground field -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

variable [IsGalois K E]

namespace Marked
variable (z : Marked red X d m) (u : z.ground.I) {P Q : Submodule K B}

def Realizes (P Q : Submodule K B) : Prop :=
  ∃ (p : z.Factor u P Q) (U : G.Representation P) (Y : G.Representation Q)
      (Z : G.Representation (Q ⧸ (P.comap Q.subtype))) (T : G.Representation (z.ground.space u)),
    U.TestMap X.rep P.subtype ∧ Y.TestMap X.rep Q.subtype ∧
    T.TestMap z.ground.pair.layer (z.ground.space u).subtype ∧
    UniversalExact U Y Z (Submodule.inclusion p.le) (P.comap Q.subtype).mkQ ∧
    Z.TestMap T p.quotient.toLinearMap ∧
    ∀ i : z.group.Fibre u, ∃ e : commutant Z ≃ₐ[K] z.group.field u i,
      ∀ (f : commutant Z) (x : Q ⧸ (P.comap Q.subtype)),
        z.group.component u i ((1:E) ⊗ₜ[K] p.quotient (f.val x)) =
          (e f).val • z.group.component u i ((1:E) ⊗ₜ[K] p.quotient x)

omit [CharP L 2] in
theorem realizes (p : z.Factor u P Q) : z.Realizes u P Q := by
  obtain ⟨U,Y,Z,T,hu,hy,ht,he,hz⟩ := literal p
  refine ⟨p,U,Y,Z,T,hu,hy,ht,he,hz,fun i =>
    ⟨(commutant_congr p.quotient hz).trans (z.group.commutantEquiv u ht i),fun f x => ?_⟩⟩
  rw [← commutant_congr_apply p.quotient hz f x]
  exact z.group.evaluate_one u ht i (commutant_congr p.quotient hz f) _

end Marked

omit [CharP L 2] in
theorem Filtered.orbit_quotient (f : Filtered red X d) (m : ℤ) (u : (f.marked m).ground.I) :
    ∃! n, Step (fun i => (f.marked i).ground)
        (f.series.stage n) (f.series.stage (n+1)) ⟨m,u⟩ ∧
      (f.marked m).Realizes u (f.series.stage n) (f.series.stage (n+1)) := by
  obtain ⟨n,h,hu⟩ := f.series.every ⟨m,u⟩
  obtain ⟨p⟩ := h.1
  exact ⟨n,⟨h,(f.marked m).realizes u p⟩,fun k hk => hu k hk.1⟩

end PhaseTwo.NormalOrbit
