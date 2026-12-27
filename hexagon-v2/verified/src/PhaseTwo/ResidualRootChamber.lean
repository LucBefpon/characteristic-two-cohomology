import PhaseTwo.ResidualRootSupport

/-!
# The positive system induced on the fixed subgroup

The sum of a weight and its image under the involution descends to
the character group of the fixed torus. Its dual carries the regular
ambient cocharacter to one with the desired signs.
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

variable {T : M.Torus r}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Plus.norm (p : Plus F w n hρ) :
    ∃ j : CharTwo.Lattice r →ₗ[ℤ] F.P, ∀ a, j (ρ a) = a+w a := by
  obtain ⟨k,hk⟩ := ρ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hρ)
  refine ⟨(LinearMap.id+w.toLinearMap).comp k,fun a => ?_⟩
  change k (ρ a)+w (k (ρ a)) = a+w a
  apply p.inj_fixed
  · rw [map_add,p.involutive,add_comm]
  · rw [map_add,p.involutive,add_comm]
  have he : ρ (k (ρ a)) = ρ a := DFunLike.congr_fun hk (ρ a)
  rw [map_add,map_add,p.restrict,p.restrict,he]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Plus.direction (p : Plus F w n hρ) (d : F.Data) :
    ∃ η : CharTwo.Lattice r, ∀ a, w a = a →
      Lattice.pair (ρ a) η = d.height a + d.height a := by
  obtain ⟨j,hj⟩ := p.norm
  exact ⟨dualMap j d.twiceRho,fun a ha => by rw [dual_pair,hj,ha,add_pair]; rfl⟩

theorem FixedEmbedding.regular (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (p : Plus F w n hρ) (e : FixedEmbedding F n hs ι)
    (ht : Placed F ρ ι T) (sep : M.separating)
    {η : CharTwo.Lattice r} (hη : ∀ a, w a = a →
      Lattice.pair (ρ a) η = d.height a + d.height a) : T.RegularLine η := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  intro b hb v hv hw
  obtain ⟨a,⟨ha,ha',hwt⟩,_⟩ := e.full_weight d p h ht sep hw hv
  have hne : a ≠ 0 := fun he => hb (ha.symm.trans (he ▸ map_zero ρ))
  have hne' : ι.tangent v ≠ 0 :=
    fun hz => hv (ι.inj_tangent e.closed (hz.trans (map_zero _).symm))
  have h₁ : d.height a ≠ 0 := regular_line rank.support _ hne _ hne' hwt
  rw [← ha,hη _ ((h.kernel _).mp ha')]
  omega

variable {D : M.Flag}

structure FixedBase (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) (ι : M.Hom G)
    (dM : D.Data) (ρ : F.P →ₗ[ℤ] D.P) : Prop where
  onto : Function.Surjective ρ
  placement : Placed F ρ ι D.T
  positive : ∀ b, b ∈ dM.roots ↔ ∃ a ∈ d.roots, w a = a ∧ ρ a = b

variable [Algebra.FiniteType K B]

theorem FixedEmbedding.base (red : G.Reductive) (redM : M.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (h : Anti F w n hs)
    (e : FixedEmbedding F n hs ι) :
    ∃ (D : M.Flag) (dM : D.Data) (ρ : F.P →ₗ[ℤ] D.P) (hρ : Function.Surjective ρ),
      Plus F w n hρ ∧ FixedBase d w ι dM ρ := by
  obtain ⟨r,ρ,hρ,p⟩ := plus_exists hn hi
  obtain ⟨T,ht⟩ := e.torus p
  obtain ⟨η,hη⟩ := p.direction d
  have hm : T.Maximal := e.maximal red d p h ht
  have sep := M.separating_of_smooth redM.smooth
  have hr := e.regular red d h p ht sep hη
  obtain ⟨P,N,hP,hN,hPN,hpos⟩ := inherited_chamber redM T hm hr
  let D : M.Flag := ⟨r,T,hm,P,N,hP,hN,hPN⟩
  obtain ⟨dM⟩ := D.data_exists redM
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hsigned (b : D.P) : b ∈ dM.signedRoots ↔ ∃ a ∈ fixedRoots d w, ρ a = b :=
    (dM.signed_roots redM b).trans (e.roots red d hn hi h p ht sep b)
  have hsub (b : D.P) (hb : b ∈ dM.roots) :
      ∃ a ∈ d.roots, w a = a ∧ ρ a = b := by
    obtain ⟨hb',v,hv,hne,hw⟩ := (dM.positive _).mp hb
    obtain ⟨a,ha,rfl⟩ := (hsigned _).mp ((dM.mem_signedRoots _).mpr (.inl hb))
    obtain ⟨ha',he⟩ := Finset.mem_filter.mp ha
    have hp := hpos _ hb' _ hv hne hw
    rw [hη _ he] at hp
    exact ⟨a,rank.support.positive_iff.mpr ⟨ha',by omega⟩,he,rfl⟩
  refine ⟨D,dM,ρ,hρ,p,hρ,ht,fun b => ⟨hsub b,?_⟩⟩
  rintro ⟨a,ha,he,rfl⟩
  have hx := (hsigned _).mpr ⟨a,Finset.mem_filter.mpr
    ⟨(d.mem_signedRoots _).mpr (.inl ha),he⟩,rfl⟩
  rcases (dM.mem_signedRoots _).mp hx with hb|hb
  · exact hb
  obtain ⟨c,hc,hc',hc''⟩ := hsub _ hb
  have hneg : c = -a := p.inj_fixed hc' (by rw [map_neg,he]) (hc''.trans (map_neg _ _).symm)
  have h₁ := rank.support.positive _ ha
  have h₂ := rank.support.positive _ hc
  rw [hneg,height,neg_pair] at h₂
  rw [height] at h₁
  omega

end
end PhaseTwo.Residual

