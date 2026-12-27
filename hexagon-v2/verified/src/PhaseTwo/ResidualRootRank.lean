import PhaseTwo.ResidualRootProjection

/-!
# Semisimple rank of the residual groups

Both root lattices have the rank of the span of the fixed roots. Adjoining
one moved root to that span already increases its rank, since the ambient
character lattice is torsion free.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] 
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {D : M.Flag} {dM : D.Data}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}

variable {C E : Type} [CommRing C] [Algebra K C] [CommRing E] [Algebra K E]
    {N : AffineGroup K C} {Q : AffineGroup K E} {V : Q.Flag} {dQ : V.Data}
    {U : N.Torus F.rank} {S : N.Torus s}
    {k : M.Hom N} {l : N.Hom G} {q : N.Hom Q}

def rootLattice (d : F.Data) : Submodule ℤ F.P :=
  Submodule.span ℤ (d.roots : Set F.P)

def ssRank (d : F.Data) : ℕ := Module.finrank ℤ (rootLattice d)

def fixedRootLattice (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Submodule ℤ F.P :=
  Submodule.span ℤ {a | a ∈ d.roots ∧ w a = a}

theorem fixedRootLattice_le (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) :
    fixedRootLattice d w ≤ rootLattice d :=
  Submodule.span_mono (fun _ ha => ha.1)

theorem fixedRootLattice_fixed {a : F.P} (ha : a ∈ fixedRootLattice d w) : w a = a := by
  refine Submodule.span_induction (fun _ hx => hx.2) (map_zero w)
    (fun x y _ _ hx hy => by rw [map_add,hx,hy])
    (fun k x _ hx => by rw [map_smul,hx]) ha

theorem Projected.lattice {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j) :
    (rootLattice dQ).map j = fixedRootLattice d w := by
  rw [rootLattice,Submodule.map_span,fixedRootLattice]
  congr 1
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨(z.positive b).mp hb,z.fixed b⟩
  rintro ⟨ha,hf⟩
  obtain ⟨b,rfl⟩ := (z.image a).mpr hf
  exact ⟨b,(z.positive b).mpr ha,rfl⟩

theorem Projected.rank {j : V.P →ₗ[ℤ] F.P} (z : Projected d w dQ j) :
    ssRank dQ = Module.finrank ℤ (fixedRootLattice d w) := by
  rw [← z.lattice]
  exact (Submodule.equivMapOfInjective j z.injective (rootLattice dQ)).finrank_eq

theorem FixedBase.lattice (b : FixedBase d w ι dM u) :
    (fixedRootLattice d w).map u = rootLattice dM := by
  rw [fixedRootLattice,Submodule.map_span,rootLattice]
  congr 1
  ext y
  rw [Finset.mem_coe,b.positive]
  exact ⟨fun ⟨a,⟨ha,hf⟩,he⟩ => ⟨a,ha,hf,he⟩,
    fun ⟨a,ha,hf,he⟩ => ⟨a,⟨ha,hf⟩,he⟩⟩

theorem FixedBase.rank (p : Plus F w n hu) (b : FixedBase d w ι dM u) :
    ssRank dM = Module.finrank ℤ (fixedRootLattice d w) := by
  let g := u.comp (fixedRootLattice d w).subtype
  have hg : Function.Injective g := fun x y he => Subtype.ext
    (p.inj_fixed (fixedRootLattice_fixed x.property) (fixedRootLattice_fixed y.property) he)
  have he : LinearMap.range g = rootLattice dM := by
    rw [show g = u.comp (fixedRootLattice d w).subtype from rfl,LinearMap.range_comp,
      Submodule.range_subtype,b.lattice]
  rw [ssRank,← he]
  exact (LinearEquiv.ofInjective g hg).finrank_eq.symm

theorem rank_lt_of_moved {a : F.P} (ha : a ∈ d.roots) (hm : w a ≠ a) :
    Module.finrank ℤ (fixedRootLattice d w) < ssRank d := by
  let v := (fixedRootLattice d w).subtype.coprod ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight a)
  have hv : ∀ x, v x ∈ rootLattice d := fun x => (rootLattice d).add_mem
    (fixedRootLattice_le d w x.1.property) ((rootLattice d).smul_mem x.2 (Submodule.subset_span ha))
  let f := v.codRestrict (rootLattice d) hv
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,k⟩ hx
    have he : x.val + k • a = 0 := congrArg Subtype.val hx
    have hw := congrArg w he
    rw [map_add,map_smul,fixedRootLattice_fixed x.property,map_zero] at hw
    have hz : k • (w a-a) = 0 := by
      rw [smul_sub,sub_eq_zero]
      exact add_left_cancel (hw.trans he.symm)
    have hk := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hm)
    rw [hk,zero_smul,add_zero] at he
    exact Prod.ext (Subtype.ext he) hk
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod,Module.finrank_self] at hle
  exact hle

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem rank_lt (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hne : w ≠ LinearEquiv.refl ℤ F.P) :
    Module.finrank ℤ (fixedRootLattice d w) < ssRank d := by
  by_contra! h
  apply hne
  apply LinearEquiv.ext
  apply preserves_pos_id red d hn
  intro a ha
  by_cases hw : w a = a
  · rwa [hw]
  exact False.elim ((not_lt_of_ge h) (rank_lt_of_moved ha hw))

theorem Projected.rank_lt {j : V.P →ₗ[ℤ] F.P} (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hne : w ≠ LinearEquiv.refl ℤ F.P)
    (z : Projected d w dQ j) : ssRank dQ < ssRank d :=
  z.rank.trans_lt (Residual.rank_lt red d hn hne)

theorem FixedBase.rank_lt (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hne : w ≠ LinearEquiv.refl ℤ F.P) (p : Plus F w n hu)
    (b : FixedBase d w ι dM u) : ssRank dM < ssRank d :=
  (b.rank p).trans_lt (Residual.rank_lt red d hn hne)

end
end PhaseTwo.Residual

