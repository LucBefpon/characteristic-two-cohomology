import PhaseTwo.ManuscriptEarlyLongBasis
import PhaseTwo.ManuscriptEarlyLocalModelAt
import AstraSprint.Local52

/-! # Lemma 5.2 for arbitrary involution cascades -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.G2SL4 PhaseTwo.Manuscript.Local CharTwo.Hexagon.Local52

/-- Both hypotheses of Proposition 4.3, with the resulting étale models
for the actual restricted algebra and any choice of coordinates. -/
theorem Frame.slice {d : ℕ} (e : Module.Basis (Fin d) K r.W) :
    Nonempty (Slice.Data r.hy (PhaseTwo.Manuscript.Bar.law r.product e)) ∧
    Nonempty (Slice.Models r.hy (PhaseTwo.Manuscript.Bar.law r.product e)) := by
  obtain ⟨s⟩ := (r.blocks e).slice
  exact ⟨⟨s⟩,Slice.proposition4_3 r.red s⟩

theorem Frame.coordinates : ∃ (j : ℕ) (e : Module.Basis (Fin j) K r.W),
    Nonempty (Slice.Data r.hy (PhaseTwo.Manuscript.Bar.law r.product e)) ∧
    Nonempty (Slice.Models r.hy (PhaseTwo.Manuscript.Bar.law r.product e)) := by
  let := M.finite_lie
  exact ⟨_,Module.finBasis K r.W,r.slice (Module.finBasis K r.W)⟩

/-- The full statement with the intrinsic Ext stalk. The dimension
clause here uses the global comparison, independently of the local
lift just constructed. -/
theorem lemma5_2 {F : G.Flag} {d : F.Data} (red : G.Reductive)
    {p : d.RootGroups} (hp : p.RootSpaces) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) {C : Finset F.P} (hc : InvolutionCascade d w C) :
    let n := cascadeLift p hc.sub
    let x := cascadeSumVec p C
    ∃ (hx : G.rsq x = 0),
      (IsDomain (CharTwo.Local.At (extPoint x hx)) ∧
        ringKrullDim (CharTwo.Local.At (extPoint x hx)) = ↑d.D) ∧
      ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π)
        (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
        (M : AffineGroup K B) (ι : M.Hom G),
        Anti F w n hs ∧ M.Reductive ∧ FixedEmbedding F n hs ι ∧
        let D := defect F n ι
        let E := Fin (r_w w - a_w w) → K
        let W := (M.lie ⧸ D) × E
        ∃ (P : RestrictedLie K W),
          (∀ (v : M.lie) (a : E), P.rsq (D.mkQ v,a) = (D.mkQ (M.rsq v),0)) ∧
          (∀ (v u : M.lie) (a b : E), P.bracket (D.mkQ v,a) (D.mkQ u,b) =
            (D.mkQ ((restrictedLieOfGroup M).bracket v u),0)) ∧
          ∃ (j : ℕ) (e : Module.Basis (Fin j) K W),
            Nonempty (Slice.Data hx (PhaseTwo.Manuscript.Bar.law P e)) ∧
            Nonempty (Slice.Models hx (PhaseTwo.Manuscript.Bar.law P e)) := by
  intro n x
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨hi,hn⟩ := cascadeLift_spec hp hd hc
  obtain ⟨s,π,hs,h,redN,_,_,θ,hθ,u⟩ := transverse_groups red d hn hi
  have emb := fixed_embedding hθ
  have redM := u.source redN
  let t : Frame G _ :=
    ⟨red,F,d,p,hp,rank,hd,w,hw,C,hc,n,hn,hi,s,π,hs,h,redM,_,emb⟩
  refine ⟨t.hy,square_zero_ext d red x t.hy,s,π,hs,_,_,_,inferInstance,_,_,h,redM,emb,
    t.product,t.product_sq,t.product_bracket,?_⟩
  exact t.coordinates

end
end PhaseTwo.Manuscript.Long
