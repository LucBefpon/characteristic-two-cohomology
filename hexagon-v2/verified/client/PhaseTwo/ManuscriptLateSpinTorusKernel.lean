import PhaseTwo.ManuscriptLateSpinMu

/-! # Corollaries 12.4 and 12.5, the vector kernel on the full split torus -/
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem diagonal (t : Fin F.rank → Rˣ) (a b : Slot n) :
    (F.T.splitMap.hom R t).eval (M.V.mat a b) =
      if b = a then ((monomials t (M.c.weight a)).toMul : R) else 0 := by
  have h : F.T.splitMap.pull (M.V.mat a b) =
      if b = a then F.T.splitMap.pull (F.T.charLift (M.c.weight a)) else 0 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← SplitMap.hom_eval,F.T.splitMap_ground,M.V.matrix,M.weights.scale]
    split
    · next he =>
      rw [← SplitMap.hom_eval,F.T.splitMap_ground,F.T.charLift_eval]
      simp [he,vec]
    next hn => simp [vec,hn]
  rw [SplitMap.hom_eval,h]
  split
  · rw [← SplitMap.hom_eval,char_test]
  rw [map_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem radical_torus (t : Fin F.rank → Rˣ) (a : Slot n) :
    (F.T.splitMap.hom R t).eval (M.w a) = 0 := by
  have h : F.T.splitMap.pull (M.w a) = 0 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← SplitMap.hom_eval,F.T.splitMap_ground,map_zero]
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [← map_pow,M.sq,M.weights.torus]
  rw [SplitMap.hom_eval,h,map_zero]

theorem torus_kernel (t : Fin F.rank → Rˣ) :
    M.vectorHom (F.T.splitMap.hom R t) = 1 ↔ ∀ i, monomials t (M.c.u i) = 0 := by
  constructor
  · intro h i
    apply Additive.toMul.injective
    apply Units.ext
    have he := congrArg (fun g : SO.End n alt R =>
      g (.inl (Sp.place (f i))) (.inl (Sp.place (f i)))) h
    change (F.T.splitMap.hom R t).eval (M.coeff _ _) = _ at he
    rw [M.coeff_p,M.diagonal,ite_eq_left rfl,Matrix.one_apply_eq] at he
    exact he
  intro h
  have hw (a : Slot n) : monomials t (M.c.weight a) = 0 := by
    obtain ⟨i,_|_⟩ := a
    · change monomials t (-M.c.u i) = 0
      rw [map_neg,h,neg_zero]
    exact h i
  ext i j
  change (F.T.splitMap.hom R t).eval (M.coeff i j) = _
  cases j with
  | inr j => cases i <;> simp [coeff,Matrix.one_apply]
  | inl j =>
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    cases i with
    | inr i => rw [M.coeff_w,M.radical_torus]; simp
    | inl i =>
      obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 i
      rw [M.coeff_p,M.diagonal,hw]
      simp [Matrix.one_apply,(Sp.place_bijective n).1.eq_iff]

def spinAxis : Rˣ →* G.Point R := (F.T.splitMap.hom R).comp M.c.axisPoint

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem recover (u : Rˣ) :
    (M.spinAxis u).eval (F.T.charLift M.c.character) = u := by
  rw [spinAxis,MonoidHom.comp_apply,char_test,M.c.spin_eval]

theorem axis_kernel (u : Rˣ) (hu : u^2 = 1) : M.vectorHom (M.spinAxis u) = 1 :=
  (M.torus_kernel _).mpr (M.c.axis_killed u hu)

theorem torus_kernel_eq (h : M.vectorHom z = 1) (ht : z ∈ (F.T.splitMap.hom R).range) :
    ∃ u : Rˣ, u^2 = 1 ∧ M.spinAxis u = z := by
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨u,hu,he⟩ := M.c.classify t ((M.torus_kernel _).mp h)
  exact ⟨u,hu,congrArg (F.T.splitMap.hom R) he⟩

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
