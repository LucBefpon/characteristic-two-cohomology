import PhaseTwo.ManuscriptLateSpinQuadratic

/-! # Corollaries 12.4 and 12.5, the vector action preserves the split quadratic form -/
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

def correction : SO.Vec n A := fun i => M.w ((Sp.order n).symm i)

def atPoint (g : G.Point R) : SO.End n alt R := M.coeff.map g.eval

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem correction_square (i : Letter n) :
    SO.quad ((Sp.matrix M.V).col i) = M.correction i ^ 2 := by
  obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
  have h := (Sp.order n).symm_apply_apply a
  change (Sp.order n).symm (Sp.place a) = a at h
  rw [correction,h,M.sq,Model.defectColumn,quad,half,SO.quad]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (Sp.matrix_entry M.V a (e j)) (Sp.matrix_entry M.V a (f j))

theorem orthogonal (g : G.Point R) : SO.Orthogonal (M.atPoint g) := by
  let U : Sp.Mat n A := ⟨Sp.matrix M.V,Sp.matrix_form M.V M.sep⟩
  let V := Sp.Mat.map n g.eval.toRingHom U
  let w := g.eval ∘ M.correction
  have he : M.atPoint g = SO.lift alt V.val w :=
    SO.lift_map g.eval.toRingHom U.val M.correction
  rw [he]
  rcases subsingleton_or_nontrivial R with hh|hh
  · exact ⟨⟨SO.lift_fixed _ _,fun _ => Subsingleton.elim _ _⟩,SO.lift_unit V _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  apply SO.lift_orthogonal V w
  · intro h
    funext i
    exact (congrArg g.eval (M.w_zero h _)).trans (map_zero _)
  intro i
  have hv := congrArg g.eval (M.correction_square i)
  rw [map_pow] at hv
  exact (SO.quad_map ((Sp.matrix M.V).col i) g.eval.toRingHom).symm.trans hv

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem w_one (a : Slot n) : G.ε (M.w a) = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← map_pow,M.sq,M.V.defect_one]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem at_one : M.atPoint (1 : G.Point R) = 1 := by
  change (SO.lift alt (Sp.matrix M.V) M.correction).map
    (1 : G.Point R).eval.toRingHom = _
  rw [SO.lift_map]
  have hv : (fun i => (1 : G.Point R).eval.toRingHom (M.correction i)) = 0 := by
    funext i
    change (1 : G.Point R).eval (M.w _) = 0
    rw [Point.one_eval,M.w_one,map_zero]
  have hp : (Sp.matrix M.V).map (1 : G.Point R).eval.toRingHom = 1 := by
    ext i j
    obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 i
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    change (1 : G.Point R).eval (Sp.matrix M.V _ _) = _
    rw [Sp.matrix_entry,Point.one_eval,M.mat_one]
    simp [Matrix.one_apply,(Sp.place_bijective n).1.eq_iff,vec,Pi.single_apply]
  rw [hp,hv,SO.lift_one]

theorem special (g : G.Point K) : SO.Special (M.action g) := by
  let := M.red.domain
  have hu : SO.Orthogonal M.coeff := by
    have h := M.orthogonal (⟨AlgHom.id K A⟩ : G.Point A)
    have he : M.atPoint (⟨AlgHom.id K A⟩ : G.Point A) = M.coeff := by ext; rfl
    rwa [he] at h
  exact SO.connected (M.orthogonal g) M.coeff hu g.eval (1 : G.Point K).eval rfl M.at_one

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
