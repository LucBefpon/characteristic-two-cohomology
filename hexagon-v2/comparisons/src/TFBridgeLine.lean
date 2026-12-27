import TFBridgeNormalizer

/-!
# The lifted doubled coordinate and the infinitesimal kernel

Testing the first-coordinate cocharacter against the actual switched
slots gives its integral sign. The common ideal is also obtained by
evaluation at a single point over the dual numbers.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.DerivedCover
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing R]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
    {π : G.Hom (special K n alt)} {F : G.Flag} {g : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {k : Fin n}

/-- The actual scheme-kernel ideal is detected by the marked dual-number point. -/
theorem jet_ideal (a : Axis π) :
    RingHom.ker (a.point (unitJet K) (unitJet_sq K)).eval.toRingHom =
      (SchemeKernel.equations π).ideal := by
  apply le_antisymm
  · let U := SchemeKernel.equations π
    let x : G.Point U.Coord := ⟨U.π⟩
    have hx : π.point x = 1 := U.universal
    obtain ⟨s,hs,hsx⟩ := (a.kernel x).mp hx
    let p := specialize K (s-1) (deviation K hs)
    have hp : p (unitJet K) = s := by
      rw [unitJet,map_add,map_one,show p _ = _ from specialize_epsilon _ _,add_comm,sub_add_cancel]
    have e : Point.extend p (a.point (unitJet K) (unitJet_sq K)) = x := by
      rw [a.natural]
      have he {b c : U.Coord} (hb : b^2 = 1) (hc : c^2 = 1) (e : b = c) :
          a.point b hb = a.point c hc := by subst c; rfl
      exact (he _ hs hp).trans hsx
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change x.eval f = 0
    rw [← e,Point.extend_eval,show (a.point (unitJet K) (unitJet_sq K)).eval f = 0 from hf,map_zero]
  exact ((SchemeKernel.equations π).test _ _).mp (a.killed (unitJet_sq K))

/-- Desired projected action of the positive doubled k-th coordinate. -/
def squareWeight (k i : Fin n) (b : Bool) (u : Rˣ) : Rˣ :=
  if i = k then (if b then (u^2)⁻¹ else u^2) else 1

theorem squareWeight_turn (hk : k.val < r) (i : Fin n) (b : Bool) (u : Rˣ) :
    squareWeight k i (turn r i b) u = squareWeight k i b u⁻¹ := by
  by_cases e : i = k
  · subst i
    cases b <;> simp [squareWeight,turn,hk]
  simp [squareWeight,e]

variable [IsAlgClosed K]

def along (F : G.Flag) (y : F.Y) : G.SplitMap 1 where
  hom S _ _ := {
    toFun t := F.T.splitMap.hom S (fun i => t 0 ^ y i)
    map_one' := by simp; exact map_one _
    map_mul' t u := by
      rw [← map_mul]
      exact congrArg (F.T.splitMap.hom S) (funext fun i => mul_zpow _ _ _) }
  natural := by
    intro S T _ _ _ _ p t
    change Point.extend p (F.T.splitMap.hom S (fun i => t 0 ^ y i)) =
      F.T.splitMap.hom T (fun i => (Units.map p.toRingHom.toMonoidHom (t 0)) ^ y i)
    rw [F.T.splitMap.natural]
    exact congrArg (F.T.splitMap.hom T) (funext fun i => map_zpow _ _ _)

omit [CharP K 2] in
theorem along_apply [Algebra K R] (y : F.Y) (u : Rˣ) :
    (along F y).hom R (fun _ => u) = F.T.splitMap.hom R (fun i => u ^ y i) := rfl

theorem inverted (a : Axis π) (h : Swaps r (toMatrix (π.point g)))
    (hw : F.Implements g w.toLinearMap) (hk : k.val < r) (y : F.Y)
    (proj : ∀ (u : Kˣ) i b, (toMatrix (π.point (F.T.τ (fun j => u ^ y j)))).mulVec
      (slot K alt i b) = (squareWeight k i b u).val • slot K alt i b) (u : Kˣ) :
    torusAct w.toLinearMap (fun j => u ^ y j) = (fun j => u ^ y j)⁻¹ := by
  apply F.T.injective
  apply ground_injective a
  apply AxisImage.slot_ext
  intro i b
  have e := signed_slot h hw (fun j => u ^ y j) i b (proj u i (turn r i b))
  rw [squareWeight_turn hk] at e
  have hi : (fun j => u ^ y j)⁻¹ = (fun j => u⁻¹ ^ y j) :=
    funext fun j => (inv_zpow u (y j)).symm
  rw [e,hi,proj]

omit [CharP K 2] in
theorem integral_sign (y : F.Y)
    (inv : ∀ u : Kˣ, torusAct w.toLinearMap (fun j => u ^ y j) = (fun j => u ^ y j)⁻¹)
    (b : F.P) : pair (w b) y = -pair b y := by
  apply eq_neg_of_add_eq_zero_left
  apply powers_separate (K := K)
  intro u
  have e := character_torusAct w.toLinearMap b (fun j => u ^ y j)
  rw [inv,character_inv] at e
  rw [zpow_add,← eval_cochar,← eval_cochar,ringCharacter_eq_character,ringCharacter_eq_character]
  change character (w.toLinearMap b) _ * _ = _
  rw [← e,inv_mul_cancel]

/-- The ideal of the difference image vanishes along the whole cocharacter. -/
theorem whole_line (a : Axis π) (y : F.Y)
    (inv : ∀ u : Kˣ, torusAct w.toLinearMap (fun j => u ^ y j) = (fun j => u ^ y j)⁻¹) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      RingHom.ker (along F y).pull.toRingHom := by
  apply line_ideal a
  intro u
  refine ⟨fun j => u ^ y j,?_,?_⟩
  · rw [along_apply,F.T.splitMap_ground]
  rw [along_apply,F.T.splitMap_ground,inv,map_inv,map_inv]

#print axioms jet_ideal
#print axioms squareWeight_turn
#print axioms along
#print axioms inverted
#print axioms integral_sign
#print axioms whole_line
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
