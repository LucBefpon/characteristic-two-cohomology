import PhaseTwo.MinorTranslate
import PhaseTwo.ACNoJet

/-! # Principal minors with arbitrary even simple pairings -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC


variable {f : A}

def EvenWeight (d : F.Data) (lam : F.P) : Prop :=
  ∀ i : Node d, Even (Lattice.pair lam (d.coroot i.val))

def RightSquares (G : AffineGroup K A) (f : A) : Prop :=
  ∀ g : G.Point K, ∃ r : A, G.regularR g f * f = r^2

def LeftSquares (G : AffineGroup K A) (f : A) : Prop :=
  ∀ g : G.Point K, ∃ r : A, G.regularL g f * f = r^2

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem factor_ratio [IsDomain A] {x y : A} {r n : ℕ} (h : Minor.Ratio (r*n) x y) :
    Minor.Ratio n x y := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨a^r,b^r,pow_ne_zero _ hb,by rw [← pow_mul,← pow_mul,e]⟩

theorem EvenWeight.right (h : EvenWeight d lam) (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) : RightSquares G f := by
  let := red.domain
  let := red.normal
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let p := rank.rootGroups hnd
  have hn : 0 < (2 : ℕ) := by decide
  have hp : Minor.preserving G hf.nonzero hn = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p
    · rintro _ ⟨t,rfl⟩
      obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (character (-lam) t : K) hn
      change Minor.Ratio 2 f (G.rightPull (F.T.τ t) f)
      exact ⟨algebraMap K A r,1,one_ne_zero,by
        rw [one_pow,one_mul,← map_pow,hr,← Algebra.smul_def]
        exact hf.torus t⟩
    intro a ha hs t
    constructor
    · obtain ⟨z,hz⟩ := h ⟨a,hs⟩
      change Lattice.pair lam (d.coroot a) = z+z at hz
      have hpos := hd a ha
      have hr : Lattice.pair lam (d.coroot a) = (↑(z.toNat*2 : ℕ) : ℤ) := by omega
      exact factor_ratio (Minor.root_ratio red hd hf (rank.spaces hnd) ha hs (Or.inr hr) t)
    have he : G.rightPull ((p.root a ha).minus.u t) f = f :=
      hf.lower _ ((p.root a ha).negative t)
    change Minor.Ratio 2 f (G.rightPull ((p.root a ha).minus.u t) f)
    rw [he]
    exact Minor.Ratio.refl _ _
  intro g
  have hratio : Minor.Ratio 2 f (G.rightPull g f) :=
    (show g ∈ Minor.preserving G hf.nonzero hn by rw [hp]; exact Subgroup.mem_top _)
  obtain ⟨r,hr⟩ := Minor.Ratio.clear hn hratio
  refine ⟨r,?_⟩
  rw [show 2-1 = (1 : ℕ) from rfl,pow_one] at hr
  exact hr

end
end PhaseTwo.Span
