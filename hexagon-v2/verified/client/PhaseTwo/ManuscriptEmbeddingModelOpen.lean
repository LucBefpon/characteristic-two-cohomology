import PhaseTwo.ManuscriptEmbeddingComponents

/-!
# Propagation of a closed condition from a principal open subgroup locus
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra.FiniteType K A]
    {Q : Ideal R} {c : R} {v : S}

theorem dense_translates (H : Subgroup (G.Point K)) (hc : G.Connected (H : Set (G.Point K)))
    {W : Type} [CommRing W] [Algebra K W]
    (f : S →ₗ[K] W) (P : Ideal W) (hv : f v ∉ P)
    (h : ∀ g ∈ H, f (Y.act g v) ∉ P → X.act g c ∈ Q) :
    ∀ g ∈ H, X.act g c ∈ Q := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let N := P.restrictScalars K
  let M := Q.restrictScalars K
  have hn : N.mkQ (f v) ≠ 0 := fun h₀ => hv ((Submodule.Quotient.mk_eq_zero N).mp h₀)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hn
  let u := (l.comp N.mkQ).comp f
  have ev (g : G.Point K) : g.eval (Y.rep.coeff u v) = u (Y.act g v) :=
    (Y.rep.coeff_eval u (G.pointDual g) v).trans (congrArg u (Y.act_rep g v))
  have hi : Y.rep.coeff u v ∉ vanishIdeal (H : Set (G.Point K)) := by
    intro hm
    have hh := hm 1 H.one_mem
    rw [ev,Y.act_one,AlgHom.id_apply] at hh
    exact one_ne_zero (hl.symm.trans hh)
  intro g hg
  change X.act g c ∈ M
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro k
  let w := k.comp M.mkQ
  have ew (g : G.Point K) : g.eval (X.rep.coeff w c) = w (X.act g c) :=
    (X.rep.coeff_eval w (G.pointDual g) c).trans (congrArg w (X.act_rep g c))
  have hm : X.rep.coeff w c * Y.rep.coeff u v ∈ vanishIdeal (H : Set (G.Point K)) := by
    intro t ht
    rw [map_mul,ew,ev]
    by_cases hh : f (Y.act t v) ∈ P
    · have he : u (Y.act t v) = 0 :=
        (congrArg l ((Submodule.Quotient.mk_eq_zero N).mpr hh)).trans (map_zero l)
      rw [he,mul_zero]
    have he : w (X.act t c) = 0 :=
      (congrArg k ((Submodule.Quotient.mk_eq_zero M).mpr (h t ht hh))).trans (map_zero k)
    rw [he,zero_mul]
  exact (ew g).symm.trans (((hc.prime.mem_or_mem hm).resolve_right hi) g hg)

end
end PhaseTwo.ManuscriptEmbedding.Model
