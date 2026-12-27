import PhaseTwo.ManuscriptLateSpinKernel

/-! # Corollaries 12.4 and 12.5, centrality of the vector kernel -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open SO (Index Tail)
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open scoped TensorProduct
variable {z y' : G.Point R} {I J : Ideal R}
open PhaseTwo.DerivedCover

theorem central (h : M.vectorHom z = 1) : z ∈ Subgroup.center (G.Point R) := by
  have hs := (Perpendicular.simply M.red M.c.coords).1
  let b := Point.extend (G := G) (Algebra.ofId K R)
  let U := (Subgroup.centralizer ({z} : Set (G.Point R))).comap b
  have hu : Subgroup.normalClosure (Set.range (scTorusMap d K)) ≤ U := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨q,rfl⟩ := isConj_iff.mp hs
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    let g := AffineGroup.base R q
    let t := corootProduct d K s
    let a := AffineGroup.base R (F.T.τ t)
    have hx : g⁻¹*z*g ∈ (F.T.splitMap.hom R).range := by
      apply M.kernel_in_torus
      simpa only [inv_inv] using M.kernel_conjugate h g⁻¹
    have he : g⁻¹*z*g*a = a*(g⁻¹*z*g) := Rep.commutes_of_torus hx t
    change z * AffineGroup.base R _ = AffineGroup.base R _ * z
    rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,base_mul,base_mul,base_inv]
    change z * (g*a*g⁻¹) = g*a*g⁻¹*z
    calc
      _ = g * (g⁻¹*z*g*a) * g⁻¹ := by group
      _ = _ := by rw [he]; group
  rw [sc_normal M.red d,hs.perfect] at hu
  apply Rep.central_of_base M.sep
  intro g
  have hg : AffineGroup.base R g ∈ Subgroup.centralizer ({z} : Set (G.Point R)) :=
    hu (Subgroup.mem_top g)
  exact (Subgroup.mem_centralizer_iff.mp hg z (Set.mem_singleton _)).symm

theorem scheme_center (h : M.vectorHom z = 1) : z ∈ SchemeCenter.points G R :=
  fun _ _ _ p => M.central (M.kernel_base h p)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
