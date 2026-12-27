import PhaseTwo.ResidualRootQuotient
import PhaseTwo.ResidualRootSimple

/-!
# Based residual root data for Theorem C

The compatible bases are constructed by `Anti.bases`. The two residual
groups have the same semisimple rank, strictly smaller than the ambient
rank for every nonidentity Weyl involution. At an open representative
their simple systems are the fixed part of the ambient simple system.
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
    {hs : Function.Surjective π} {D : M.Flag} {dM : D.Data}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}

variable {C E : Type} [CommRing C] [Algebra K C] [CommRing E] [Algebra K E]
    {N : AffineGroup K C} {Q : AffineGroup K E} {V : Q.Flag} {dQ : V.Data}
    {U : N.Torus F.rank} {S : N.Torus s}
    {k : M.Hom N} {l : N.Hom G} {q : N.Hom Q}

theorem residual_ranks {j : V.P →ₗ[ℤ] F.P} (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hne : w ≠ LinearEquiv.refl ℤ F.P)
    (p : Plus F w n hu) (b : FixedBase d w ι dM u) (z : Projected d w dQ j) :
    ssRank dM = ssRank dQ ∧ ssRank dQ < ssRank d ∧
    p_w d w + dM.N = d.N ∧ p_w d w + dQ.N = d.N := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact ⟨(b.rank p).trans z.rank.symm,z.rank_lt red hn hne,
    b.count p rank.support.signed,z.count rank.support.signed⟩

theorem FixedBase.open_simple (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (p : Plus F w n hu) (b : FixedBase d w ι dM u) :
    ((simpleRoots d.roots).filter (fun a => w a = a)).image u = simpleRoots dM.roots := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have h {a : F.P} (hf : w a = a) :=
    b.simple p rank.support.positive (open_label red d hi hn (open_cell_self ho)).2.2 hf
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ha',hf⟩ := Finset.mem_filter.mp ha
    exact (h hf).mpr ha'
  intro hx
  obtain ⟨a,_,hf,rfl⟩ := (b.positive _).mp (mem_simpleRoots.mp hx).1
  exact ⟨a,Finset.mem_filter.mpr ⟨(h hf).mp hx,hf⟩,rfl⟩

end
end PhaseTwo.Residual

