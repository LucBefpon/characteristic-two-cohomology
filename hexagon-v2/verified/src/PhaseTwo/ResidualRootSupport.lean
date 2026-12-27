import PhaseTwo.ResidualRootWeight

/-!
# The signed roots of the fixed group
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

open CharTwo.AstraSprint.Levi
variable {T : M.Torus r}

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem Plus.inj_fixed (p : Plus F w n hρ) {a b : F.P}
    (ha : w a = a) (hb : w b = b) (he : ρ a = ρ b) : a = b := by
  have h : w (a-b) = -(a-b) := (p.kernel _).mp (by rw [map_sub,he,sub_self])
  rw [map_sub,ha,hb] at h
  funext i
  have he' : a i - b i = -(a i - b i) := congrFun h i
  omega

theorem FixedEmbedding.parameter (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (e : FixedEmbedding F n hs ι)
    {a : F.P} (ha : a ∈ fixedRoots d w) (q : F.Parameter a) (t : K) :
    q.u t ∈ ι.point.range := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hr := rank.spaces hd
  refine (e.image _).mpr ⟨line_subcentral hs ((h.kernel _).mpr (Finset.mem_filter.mp ha).2) q t,?_⟩
  have he := fixed_parameter_commutes hr hd hn hi ha q t
  have hg := inv_eq_of_mul_eq_one_right (show n*n = 1 by rw [← sq,hi])
  rw [hg] at he ⊢
  exact he

theorem FixedEmbedding.root_lift (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (e : FixedEmbedding F n hs ι) (ht : Placed F ρ ι T)
    {a : F.P} (ha : a ∈ fixedRoots d w) {v : G.lie} (hv : F.T.Weight a v) :
    ∃ y : M.lie, ι.tangent y = v ∧ T.Weight (ρ a) y := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let z := rank.rootGroups hd
  have hr : z.RootSpaces := rank.spaces hd
  have hu : v ∈ subgroupLie (ι.point (R := K)).range := by
    rcases (d.mem_signedRoots a).mp (Finset.mem_filter.mp ha).1 with hp|hp
    · obtain ⟨c,rfl⟩ := hr.plus _ hp v hv
      exact (subgroupLie _).smul_mem c ((z.root a hp).plus.vector_in (e.parameter red d hn hi h ha _))
    have hw : F.T.Weight (- -a) v := by rwa [neg_neg]
    have hf : - -a ∈ fixedRoots d w := by rwa [neg_neg]
    obtain ⟨c,rfl⟩ := hr.minus _ hp v hw
    exact (subgroupLie _).smul_mem c ((z.root (-a) hp).minus.vector_in (e.parameter red d hn hi h hf _))
  obtain ⟨y,rfl⟩ := tangent_lift e.closed hu
  exact ⟨y,rfl,ht.weight e.closed hv⟩

theorem FixedEmbedding.roots (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (h : Anti F w n hs) (p : Plus F w n hρ) (e : FixedEmbedding F n hs ι)
    (ht : Placed F ρ ι T) (sep : M.separating) (b : CharTwo.Lattice r) :
    (b ≠ 0 ∧ ∃ v : M.lie, v ≠ 0 ∧ T.Weight b v) ↔
      ∃ a ∈ fixedRoots d w, ρ a = b := by
  constructor
  · rintro ⟨hb,v,hv,hv'⟩
    obtain ⟨a,⟨ha,ha',hw⟩,_⟩ := e.full_weight d p h ht sep hv' hv
    have hn' : a ≠ 0 := fun he => hb (ha.symm.trans (he ▸ map_zero ρ))
    have hne : ι.tangent v ≠ 0 :=
      fun hz => hv (ι.inj_tangent e.closed (hz.trans (map_zero _).symm))
    exact ⟨a,Finset.mem_filter.mpr ⟨(d.signed_roots red a).mpr
      ⟨hn',_,hne,hw⟩,(h.kernel _).mp ha'⟩,ha⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨ha',hw⟩ := Finset.mem_filter.mp ha
  obtain ⟨hne,v,hv,hv'⟩ := (d.signed_roots red a).mp ha'
  obtain ⟨y,hy,hy'⟩ := e.root_lift red d hn hi h ht ha hv'
  refine ⟨fun he => hne (p.inj_fixed hw (map_zero _) (he.trans (map_zero _).symm)),y,?_,hy'⟩
  exact fun he => hv (hy.symm.trans ((congrArg ι.tangent he).trans (map_zero _)))

end
end PhaseTwo.Residual

