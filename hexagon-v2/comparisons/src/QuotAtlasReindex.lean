import QuotAtlasMatched

/-! Changing the invariant presentation does not change the homogeneous
quotient. The ordinary projection is kept fixed. -/
namespace QuotAtlas
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D n : ℕ} {e : C ≃ₐ[K] R}

theorem row_reindex (row : Y.OrbitRow y f F D) (e : C ≃ₐ[K] R) :
    Y.OrbitRow y (f.comp e.symm.toAlgHom) F D := by
  have hr : (Y.pullOrbit y (f.comp e.symm.toAlgHom)).range = (Y.pullOrbit y f).range := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨e.symm b,rfl⟩
    rintro ⟨b,rfl⟩
    exact ⟨e b,congrArg (Y.pullOrbit y f) (e.symm_apply_apply b)⟩
  exact ⟨row.domain,row.irreducible,row.dimension,row.detects,row.dense,row.locus_embedding,
    row.algebra_embedding.comp e.symm.injective,row.stabilizer_reduction,row.invariants,
    by rw [hr]; exact row.coordinate_squares,by rw [hr]; exact row.image,
    by rw [hr]; exact row.restriction,row.invariant⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : G.AlgebraAction C} {L : G.AlgebraAction R}
    {hf : Representation.FactorsFrobenius Z.rep} {hl : Representation.FactorsFrobenius L.rep}
    {s : G.Smooth}

theorem root_reindex (e : C ≃ₐ[K] R) :
    (Y.orbitRoot y (f.comp e.symm.toAlgHom) s).comp (untwistIso e).toAlgHom =
      Y.orbitRoot y f s := by
  let := s.reduced
  let := G.coordinate_char
  apply AlgHom.ext
  intro v
  apply frobenius_inj A 2
  change (Y.orbitRoot y _ s (untwistIso e v))^2 = (Y.orbitRoot y f s v)^2
  rw [orbitRoot_sq,orbitRoot_sq]
  exact congrArg (Y.pullOrbit y f) (e.symm_apply_apply v.val)

theorem equiv_reindex (he : (Z.untwist s hf).Equivariant (L.untwist s hl) (untwistIso e).toAlgHom)
    (hz : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    L.Equivariant Y (Y.firstInvariants.val.comp (f.comp e.symm.toAlgHom)) := by
  have ha (g : G.Point K) (v : C) : L.act g (e v) = e (Z.act g v) := by
    have h := he.on_act g (Untwist.of K C v)
    rw [untwist_act,untwist_act] at h
    exact (Untwist.of K R).injective h
  apply AlgebraAction.equivariant_of_points (G.separating_of_smooth s)
  intro g v
  obtain ⟨v,rfl⟩ := e.surjective v
  change Y.act g ((Y.firstInvariants.val.comp f) (e.symm (e v))) =
    (Y.firstInvariants.val.comp f) (e.symm (L.act g (e v)))
  rw [ha,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,hz.on_act]

theorem reindex [Algebra.FiniteType K B] (red : G.Reductive) (row : Y.OrbitRow y f F D)
    (hz : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (he : (Z.untwist red.smooth hf).Equivariant (L.untwist red.smooth hl) (untwistIso e).toAlgHom)
    (hr : Module.finrank K (Y.orbitDifferential y).range + n = D)
    {j : Untwist K R →ₐ[K] A} (hj : j.comp (untwistIso e).toAlgHom = Y.orbitRoot y f red.smooth) :
    QuotientConclusion Y y (L.untwist red.smooth hl) j n ∧
    Matched (Z.untwist red.smooth hf) (L.untwist red.smooth hl)
      (Y.orbitRoot y f red.smooth) j (untwistIso e) := by
  have h : y = y.comp (Y.act (1 : G.Point K)⁻¹) := by rw [inv_one,act_one]; rfl
  have hj' : j = Y.orbitRoot y (f.comp e.symm.toAlgHom) red.smooth := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (untwistIso e).surjective a
    exact DFunLike.congr_fun (hj.trans (root_reindex e).symm) b
  subst j
  have r := row_reindex row e
  have hy : L.Equivariant Y (Y.firstInvariants.val.comp (f.comp e.symm.toAlgHom)) :=
    equiv_reindex (s := red.smooth) (Z := Z) (hf := hf) (hl := hl) he hz
  let := red.domain
  let := source_finite red row
  let := source_finite red r
  exact ⟨construct red h r L hl hy hr,match_tests hj he
    (spectrum_image (root_injective red.smooth h row) (root_charts red h row Z hf hz))
    (spectrum_image (root_injective red.smooth h r) (root_charts red h r L hl hy))⟩

#print axioms reindex

end
end QuotAtlas
