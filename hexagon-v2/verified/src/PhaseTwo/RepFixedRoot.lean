import PhaseTwo.RepObstruction

/-!
# The reduced stabilizer in fixed root directions

An involutive normalizer acts trivially on every fixed root group by
the uniqueness of scaled root paths. Differentiate their action on
the paired point.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_kernel_reduced {R : Type} [CommRing R] [Algebra K R]
    (Y : G.AlgebraAction R) (y : R →ₐ[K] K) :
    subgroupLie (Y.stabilizer y) ≤ (Y.orbitDifferential y).ker := by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  rw [AlgebraAction.orbitDifferential_inverse]
  have he : v.val.lin (G.σ (Y.orbitAt y b) - algebraMap K A (y b)) = 0 := by
    apply hv
    intro g hg
    have hg' := (Y.mem_stabilizer_eval y g⁻¹).mp ((Y.stabilizer y).inv_mem hg)
    rw [map_sub,AlgHom.commutes,← Point.inv_eval]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hg' b)
  rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,
    show v.val.lin 1 = 0 from ((mem_lie _).mp v.property).one,smul_zero,sub_zero] at he
  exact he

theorem fixed_parameter_commutes {p : d.RootGroups} (hs : p.RootSpaces)
    (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1)
    {a : F.P} (ha : a ∈ fixedRoots d w) (q : F.Parameter a) (t : K) :
    n * q.u t * n⁻¹ = q.u t := by
  obtain ⟨har,haf⟩ := Finset.mem_filter.mp ha
  have hw : F.T.Weight a (localAd n q.vector) := by
    have h : F.T.Weight (w a) (localAd n q.vector) := hn.adjoint q.vector_weight
    rwa [haf] at h
  have hv : localAd n q.vector = q.vector := by
    have he := weightProj_diffOp_fixed_zero hs hn hi ha q.vector
    rw [diffOp_eq_sub,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
      d.weightProj_same q.vector_weight,d.weightProj_same hw] at he
    exact (sub_eq_zero.mp he).symm
  have hm : Path.Scaled F a (q.moved n) := by
    have h : Path.Scaled F (w a) (q.moved n) := q.moved_scaled n hn
    rwa [haf] at h
  have he : q.moved n = q.path := by
    apply hm.unique q.scaled hs.support hd har
    intro b
    have h := congrArg (fun z : G.lie => z.val.lin b) hv
    change (localAd n q.vector).val.lin b = q.vector.val.lin b at h
    rw [localAd,Hom.tangent_apply,q.vector_apply,q.vector_apply] at h
    exact h
  rw [← q.moved_at,he,q.path_at]

theorem fixed_root_ad_zero (red : G.Reductive) (x : Null G) {p : d.RootGroups}
    (hs : p.RootSpaces) (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    {a : F.P} (ha : a ∈ fixedRoots d w) {v : G.lie} (hv : F.T.Weight a v) :
    G.model.ad x.val v = 0 := by
  let Y := G.coneAction red.smooth
  let y := coneEval x.val x.property
  have aux {b : F.P} (hb : b ∈ fixedRoots d w) (q : F.Parameter b) (hne : q.vector ≠ 0)
      (hwt : F.T.Weight b v) : v ∈ subgroupLie (Y.stabilizer y) := by
    have hq : q.vector ∈ subgroupLie (Y.stabilizer y) := by
      apply q.vector_in
      intro t
      rw [mem_cone_stabilizer_iff,← stabilizer_expPoint_eq red x]
      have h := fixed_parameter_commutes hs hd hn (expPoint red x).property hb q t
      rw [mul_inv_eq_iff_eq_mul] at h ⊢
      exact h.symm
    obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨b,(Finset.mem_filter.mp hb).1⟩)
      q.vector_weight hne hwt
    exact Submodule.smul_mem _ c hq
  apply LinearMap.mem_ker.mp
  rw [← coneDifferential_ker red.smooth x.val x.property]
  apply orbit_kernel_reduced
  rcases (d.mem_signedRoots _).mp (Finset.mem_filter.mp ha).1 with hp|hm
  · exact aux ha (p.root a hp).plus (hs.plus_nonzero hp) hv
  exact aux (b := - -a) (by rwa [neg_neg]) (p.root (-a) hm).minus (hs.minus_nonzero hm)
    (by rwa [neg_neg])


end PhaseTwo.Rep
