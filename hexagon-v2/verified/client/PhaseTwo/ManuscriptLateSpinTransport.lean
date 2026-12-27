import PhaseTwo.ManuscriptLateSpinPreimage

/-! # Corollaries 12.4 and 12.5, the quadratic cover maps to the scheme preimage algebra -/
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

theorem relation (r : ℕ) :
    Polynomial.eval₂ (M.base r).toRingHom (M.out r (linear M.t))
      (equation (parameter K n r alt)) = 0 := by
  rw [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C,sub_eq_zero]
  change M.out r (linear M.t) ^ 2 =
    M.out r (M.toSO (Spin.quadratic (spGenP K n) (spGenV K n)))
  rw [M.toSO_parameter,map_pow]

def send (r : ℕ) : Cover K n r alt →ₐ[K] M.Preimage r :=
  AdjoinRoot.liftAlgHom _ (M.base r) _ (M.relation r)

theorem send_incl (r : ℕ) (a : Locus K n r alt) :
    M.send r (Spin.incl (parameter K n r alt) a) = M.base r a :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem send_t (r : ℕ) :
    M.send r (Spin.t (parameter K n r alt)) = M.out r (linear M.t) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem send_injective (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    Function.Injective (M.send r) := by
  let := Spin.locus_domain (K := K) (n := n) (r := r) (alt := alt)
  let := Spin.locus_char (K := K) (n := n) (r := r) (alt := alt)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply Spin.square_zero (Spin.criterion K hr hn he)
  obtain ⟨a,ha⟩ := Spin.square_base (parameter K n r alt) z
  have hh : M.base r a = 0 := by
    rw [← M.send_incl,← ha,map_pow,hz,zero_pow (by decide : 2 ≠ 0)]
  rw [ha,(map_eq_zero_iff _ (M.base_injective r)).mp hh,map_zero]

def linearMap (G : AffineGroup K A) :
    Module.Dual K G.lie →ₗ[K] G.Cone where
  toFun := linear
  map_add' a b := cone_ext fun x => by
    rw [linear_eval,map_add,linear_eval,linear_eval,LinearMap.add_apply]
  map_smul' c a := cone_ext fun x => by
    rw [linear_eval,RingHom.id_apply,map_smul,linear_eval,LinearMap.smul_apply]

def available (r : ℕ) : Submodule K (Module.Dual K G.lie) :=
  (M.send r).range.toSubmodule.comap ((M.out r).toLinearMap.comp (linearMap G))

theorem mfun_available (r : ℕ) (i j : Letter n) : M.mfun i j ∈ M.available r := by
  change M.out r (linear (M.mfun i j)) ∈ (M.send r).range
  refine ⟨Spin.incl _ (Spin.proj K n r alt (spGenP K n i j)),?_⟩
  rw [← M.toSO_p]
  exact M.send_incl _ _

theorem rfun_available (r : ℕ) (i : Letter n) : M.rfun i ∈ M.available r := by
  change M.out r (linear (M.rfun i)) ∈ (M.send r).range
  refine ⟨Spin.incl _ (Spin.proj K n r alt (spGenV K n i)),?_⟩
  rw [← M.toSO_v]
  exact M.send_incl _ _

theorem all_available (r : ℕ) : M.available r = ⊤ := by
  let := G.finite_lie
  have he : (M.available r).dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x hx
    have hh := (Submodule.mem_dualCoannihilator x).mp hx
    apply M.detect
    · intro a b
      rw [← M.mat_place]
      exact hh _ (M.mfun_available _ _ _)
    · intro a
      rw [← M.row_place]
      exact hh _ (M.rfun_available _ _)
    exact hh M.t ⟨_,M.send_t r⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M.available r),he,
    Submodule.dualAnnihilator_bot]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
