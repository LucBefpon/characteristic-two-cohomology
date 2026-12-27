import PhaseTwo.ManuscriptLateSpinPoints

/-! # Corollaries 12.4 and 12.5, the scheme preimage inside the restricted nullcone -/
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

def linear (ℓ : G.lie →ₗ[K] K) := G.polyD.restrict (G.model.linear ℓ)

def mfun (i j : Letter n) := G.jetCovector
  (M.V.mat (mate ((Sp.order n).symm j)) ((Sp.order n).symm i))

def rfun (i : Letter n) := G.jetCovector (M.w (mate ((Sp.order n).symm i)))

def toSO : Polys K n →ₐ[K] G.Cone :=
  evaluation K (Matrix.of (fun i j => linear (M.mfun i j))) fun i => linear (M.rfun i)

def preideal (r : ℕ) := Ideal.map M.toSO (locusIdeal K n r alt)
abbrev Preimage (r : ℕ) := G.Cone ⧸ M.preideal r
abbrev out (r : ℕ) := Ideal.Quotient.mkₐ K (M.preideal r)

omit [IsAlgClosed K] in
theorem linear_eval (hx : G.rsq x = 0) (ℓ : G.lie →ₗ[K] K) :
    coneEval x hx (linear ℓ) = ℓ x := G.model.atVector_linear ℓ _

omit [IsAlgClosed K] in
theorem toSO_eval (hx : G.rsq x = 0) :
    (coneEval x hx).comp M.toSO = evaluation K (M.matrix x) (M.row x) := by
  rw [toSO,Pf.eval_comp]
  have hm : (Matrix.of (fun i j => linear (M.mfun i j))).map (coneEval x hx) = M.matrix x :=
    Matrix.ext fun _ _ => linear_eval hx _
  have hv : (fun i => coneEval x hx (linear (M.rfun i))) = M.row x :=
    funext fun _ => linear_eval hx _
  rw [hm,hv]

theorem toSO_p (i j : Letter n) : M.toSO (spGenP K n i j) = linear (M.mfun i j) := by
  apply cone_ext
  intro x
  rw [← AlgHom.comp_apply,M.toSO_eval,linear_eval]
  exact congrArg (fun m => m i j) (Pf.eval_p (K := K) (M.alt_P _) (M.row x.val))

omit [IsAlgClosed K] in
theorem toSO_v (i : Letter n) : M.toSO (spGenV K n i) = linear (M.rfun i) :=
  by rw [toSO,evaluation,spGenV,MvPolynomial.aeval_X]

theorem toSO_parameter : M.toSO (Spin.quadratic (spGenP K n) (spGenV K n)) = linear M.t ^ 2 := by
  apply cone_ext
  intro x
  rw [← AlgHom.comp_apply,M.toSO_eval,Spin.eval_quadratic (M.alt_P _),map_pow,linear_eval]
  exact ((M.square_iff _).mp x.property).2.symm

theorem preideal_le (hx : M.On r x) : M.preideal r ≤ RingHom.ker (coneEval x hx.1) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  change coneEval x hx.1 (M.toSO z) = 0
  rw [← AlgHom.comp_apply,M.toSO_eval]
  exact (SO.locus_test _ z).mp hz _ _ (M.projects hx)

theorem preideal_zero (h : ∀ x, G.rsq x = 0 → (M.op x).rank ≤ r) : M.preideal r = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  apply cone_ext
  intro x
  rw [map_zero]
  exact M.preideal_le (x := x.val) (r := r) ⟨x.property,h _ x.property⟩ hz

def base (r : ℕ) : Locus K n r alt →ₐ[K] M.Preimage r :=
  Ideal.Quotient.liftₐ _ ((M.out r).comp M.toSO)
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem M.toSO h)

theorem base_injective (r : ℕ) : Function.Injective (M.base r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (locusIdeal K n r alt) a
  change Ideal.Quotient.mk (M.preideal r) (M.toSO f) = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [SO.locus_test]
  intro p w h
  obtain ⟨x,hx,rfl,rfl⟩ := M.project_onto h
  rw [← M.toSO_eval hx.1,AlgHom.comp_apply]
  exact M.preideal_le hx (Ideal.Quotient.eq_zero_iff_mem.mp ha)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
