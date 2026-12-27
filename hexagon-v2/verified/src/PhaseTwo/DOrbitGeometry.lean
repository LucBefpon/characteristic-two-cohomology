import PhaseTwo.NormalizeObstruction
import PhaseTwo.RepOpenLabel
import PhaseTwo.OrbitTangent

/-!
# The absolute tests on the actual integral closures of a paired orbit

The label comparison uses only containment of the open Borel orbit in
a Bruhat cell. The supplied normalizer need not itself be an involution.
-/
namespace PhaseTwo.Criteria
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

def OrbitAbstract (red : G.Reductive) (x : Null G) : Prop :=
  letI := coord_domain red x
  letI := group_domain red x
  Nonempty (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x)) ≃ₐ[K]
    integralClosure (Coord x.property) (FractionRing (Coord x.property)))

def OrbitStable (red : G.Reductive) (x : Null G) : Prop :=
  letI := coord_domain red x
  letI := group_domain red x
  ∃ j : ℕ, Nonempty
    (MvPolynomial (Fin j) (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x))) ≃ₐ[K]
     MvPolynomial (Fin j) (integralClosure (Coord x.property) (FractionRing (Coord x.property))))

def OrbitContract (red : G.Reductive) (x : Null G) : Prop :=
  letI := group_domain red x
  A1Contractible K (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x)))

theorem orbit_geometry (red : G.Reductive) (x : Null G) :
    List.TFAE [FixesKernelAt red x, OrbitAbstract red x, OrbitStable red x, OrbitContract red x] := by
  let := coord_domain red x
  let := group_domain red x
  obtain ⟨f,_⟩ := normalization_equiv (group_normalization red x)
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨e,_⟩ := orbit_integral_equiv red x h
    exact ⟨e.symm⟩
  tfae_have 2 → 3 := by
    rintro ⟨e⟩
    exact ⟨0,⟨MvPolynomial.mapAlgEquiv (Fin 0) e⟩⟩
  tfae_have 3 → 4 := by
    rintro ⟨j,⟨e⟩⟩
    exact a1Contractible_of_equiv f (Normalize.orbit_contract_of_stable red x e)
  tfae_have 4 → 1 := fun h => Normalize.kernel_of_contract red x (a1Contractible_of_equiv f.symm h)
  tfae_finish

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem moving_group_eq {n m : G.Point K} (hn : F.Implements n w.toLinearMap)
    (hm : F.Implements m w.toLinearMap) : moving_group F n = moving_group F m := by
  have he : fixed_torus F n = fixed_torus F m := by
    ext t
    rw [fixed_torus,fixed_torus,Subgroup.mem_inf,Subgroup.mem_inf]
    apply and_congr_right
    rintro ⟨a,rfl⟩
    obtain ⟨u,hu,h⟩ := hn a
    obtain ⟨v,hv,h'⟩ := hm a
    have huv : u = v := Lattice.character_separates_points fun b => (h b).symm.trans (h' b)
    rw [fixed_iff,fixed_iff,hu,hv,huv]
  rw [moving_group,moving_group,he]

theorem at_open_cell (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      (FixesKernelAt red x ↔ CascadeCorootsMod2Indep redL) ∧
      (FixesKernelAt red x ↔ TypeACEtaleCover redL) := by
  obtain ⟨g,hg,v,hm,_,_,_,redL,hι,ht,hc,he⟩ := orbit_kernel_test red d x
  have hm' : OpenCell F (expPoint red x).val (expPoint red (tr x g)).val := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩,hg⟩
  have h := open_cell_unique red d hn hm ho hm'
  subst v
  obtain ⟨_,_,_,FL,dL,e,_,hp,_⟩ := moving_point red d (tr x g) hm
  rw [moving_group_eq hn hm]
  exact ⟨redL,hι,ht,⟨FL,dL,e,hp⟩,hc,he⟩

end
end PhaseTwo.Criteria
