import PhaseTwo.ManuscriptLateSpinKernelGround
import PhaseTwo.ManuscriptLateSimpleCoordinates

/-! # Corollaries 12.4 and 12.5, identifying the kernel with μ₂ on all test algebras -/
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

theorem kernel_in_torus (h : M.vectorHom z = 1) : z ∈ (F.T.splitMap.hom R).range := by
  let v : G.Point z.eval.range := ⟨z.eval.rangeRestrict⟩
  let e := z.eval.range.val
  have he : Point.extend e v = z := rfl
  have hv : M.vectorHom v = 1 := by
    have ht : M.vectorHom (Point.extend e v) = M.vectorHom (Point.extend e 1) := by
      rw [he,h,map_one,map_one]
    rw [M.natural,M.natural,map_one] at ht
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun g : SO.End n alt R => g i j) ht)
  let : Algebra.FiniteType K z.eval.range := Algebra.FiniteType.of_surjective _
    z.eval.rangeRestrict_surjective
  let D := (⊥ : Ideal z.eval.range).radical
  have hm : Near v D := by
    intro a ha
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro f _
    have hg := M.kernel_ground (M.kernel_base hv f)
    change (Point.extend f v).eval a = 0
    rw [hg,Point.one_eval,(G.mem_m _).mp ha,map_zero]
  let := Algebra.FiniteType.isNoetherianRing K z.eval.range
  obtain ⟨m,hm'⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := D) (J := ⊥) le_rfl
    (IsNoetherian.noetherian _)
  have hs : (⨅ m : ℕ, D^m) = ⊥ := bot_unique ((iInf_le _ m).trans hm')
  obtain ⟨t,ht⟩ := M.torus_of_near hv hm hs
  rw [← he,← ht,F.T.splitMap.natural]
  exact ⟨_,rfl⟩

theorem kernel_iff : M.vectorHom z = 1 ↔ ∃! u : Rˣ, u^2 = 1 ∧ M.spinAxis u = z := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := M.torus_kernel_eq h (M.kernel_in_torus h)
    refine ⟨u,⟨hu,rfl⟩,fun v hv => ?_⟩
    apply Units.ext
    rw [← M.recover v,← M.recover u,hv.2]
  rintro ⟨u,⟨hu,rfl⟩,_⟩
  exact M.axis_kernel u hu

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
