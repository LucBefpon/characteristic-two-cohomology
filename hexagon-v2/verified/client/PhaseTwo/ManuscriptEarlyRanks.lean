import PhaseTwo.ManuscriptEarlyDefect
import PhaseTwo.ResidualRootSimple
import PhaseTwo.Residual

/-!
# The vector space decomposition of Lemma 5.1

The dimension count gives a noncanonical linear equivalence with the
actual quotient of Lie M and the indicated number of extra lines. The
claim here concerns underlying vector spaces only. A compatible lift
of restricted structures would be a further assertion of Lemma 5.2.
-/

namespace PhaseTwo.Manuscript.Orbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {M : AffineGroup K B} {ι : M.Hom G}
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

/-- Count the torus and the fixed roots of the residual reductive group. -/
theorem fixed_size (red : G.Reductive) (d : F.Data) (redM : M.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (h : Anti F w n hs)
    (e : FixedEmbedding F n hs ι) :
    Module.finrank K G.lie = Module.finrank K M.lie + 2*p_w d w + r_w w := by
  obtain ⟨D,dM,ρ,hρ,p,b⟩ := e.base red redM d hn hi h
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨rankM,_⟩ := root_structure K M redM D dM
  have he : ρ.ker = antiFixed w := by
    ext a
    rw [LinearMap.mem_ker, p.kernel, mem_antiFixed]
  have hr : D.rank + r_w w = F.rank := by
    have hq := ρ.ker.finrank_quotient_add_finrank
    rw [(ρ.quotKerEquivOfSurjective hρ).finrank_eq, he, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hq
    exact hq
  have hc := b.count p rank.support.signed
  rw [rank.dimension, rankM.dimension]
  omega

theorem residue_space (red : G.Reductive) (d : F.Data) (redM : M.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (h : Anti F w n hs)
    (e : FixedEmbedding F n hs ι) (x : G.lie) (hx : G.rsq x = 0)
    (hr : Module.finrank K (G.model.ad x).range = p_w d w + a_w w) :
    Nonempty ((G.model.central x (G.model_zero _ hx)).Residue ≃ₗ[K]
      ((M.lie ⧸ defect F n ι) × (Fin (r_w w - a_w w) → K))) := by
  let := G.finite_lie
  let := M.finite_lie
  let T := G.model.central x (G.model_zero _ hx)
  have hsize := T.coordinates.finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod] at hsize
  have hr' : Module.finrank K T.image = p_w d w + a_w w := hr
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hq := (defect F n ι).finrank_quotient_add_finrank
  rw [defect_size rank hn hi e] at hq
  have hm := fixed_size red d redM hn hi h e
  obtain ⟨_,_,_,p⟩ := plus_exists hn hi
  have ha := a_w_le_r_w w p.involutive
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  change Module.finrank K T.Residue = _
  omega

/-- Lemma 5.1 for the cascade representatives. The residual group and
its closed immersion into G are produced together with the equivalence. -/
theorem lemma5_1 (red : G.Reductive) {p : d.RootGroups} (hp : p.RootSpaces)
    (hw : WeylInvolution d w) {C : Finset F.P} (hc : InvolutionCascade d w C) :
    let n := cascadeLift p hc.sub
    let x := cascadeSumVec p C
    Module.finrank K (LinearMap.id - localAd n).range = p_w d w + a_w w ∧
    Module.finrank K (G.model.ad x).range = p_w d w + a_w w ∧
    ∃ (hx : G.rsq x = 0) (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s)
      (hs : Function.Surjective π) (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : Algebra.FiniteType K B) (M : AffineGroup K B) (ι : M.Hom G),
      Anti F w n hs ∧ M.Reductive ∧ FixedEmbedding F n hs ι ∧
      Nonempty ((G.model.central x (G.model_zero _ hx)).Residue ≃ₗ[K]
        ((M.lie ⧸ defect F n ι) × (Fin (r_w w - a_w w) → K))) := by
  intro n x
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨hi,hn⟩ := cascadeLift_spec hp hd hc
  have hr := lie_differential_rank hp rank.central hd hw hc
  have hx := cascadeSumVec_rsq_zero hp hd hc
  obtain ⟨s,π,hs,h,redN,_,_,θ,hθ,u⟩ := transverse_groups red d hn hi
  have e := fixed_embedding hθ
  have redM := u.source redN
  refine ⟨group_differential_rank_cascadeLift hp rank.central hd hw hc,hr,
    hx,s,π,hs,_,_,_,inferInstance,_,_,h,redM,e,?_⟩
  exact residue_space red d redM hn hi h e x hx hr

end
end PhaseTwo.Manuscript.Orbit
