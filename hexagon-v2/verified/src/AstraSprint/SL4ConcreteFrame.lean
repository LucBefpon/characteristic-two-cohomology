import AstraSprint.SL4Frame
import AstraSprint.SL4Differential

/-! The six short directions and their mutual brackets in the explicit g₂ model. -/
namespace CharTwo.AstraSprint.SL4.Concrete
noncomputable section
open G2SL4
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ei : I → Letter := ![3, 4, 11]
def fi : I → Letter := ![9, 10, 5]
def xi : I → I → Letter := ![![0,8,6], ![2,0,7], ![12,13,1]]

/-- The middle diagonal has a second nonzero coordinate. -/
def extra (i j : I) : Bool := i == 1 && j == 1

theorem ee_coeff : ∀ i j : I, ∀ r : Letter, g2StructB (ei i) (ei j) r = false := by decide
theorem ff_coeff : ∀ i j : I, ∀ r : Letter, g2StructB (fi i) (fi j) r = false := by decide

theorem ef_coeff : ∀ i j : I, ∀ r : Letter, g2StructB (ei i) (fi j) r =
    xor (xi i j == r) (extra i j && (1 == r)) := by decide

theorem xe_coeff : ∀ i j k : I, ∀ r : Letter,
    xor (g2StructB (xi i j) (ei k) r) (extra i j && g2StructB 1 (ei k) r) =
    xor ((j == k) && (ei i == r)) ((i == j) && (ei k == r)) := by decide

theorem xf_coeff : ∀ i j k : I, ∀ r : Letter,
    xor (g2StructB (xi i j) (fi k) r) (extra i j && g2StructB 1 (fi k) r) =
    xor ((i == k) && (fi j == r)) ((i == j) && (fi k == r)) := by decide

theorem covers : ∀ r : Letter, (∃ i, ei i = r) ∨ (∃ i, fi i = r) ∨
    (∃ i j, xi i j = r ∧ extra i j = false) := by decide

variable (K : Type) [Field K]

theorem coord (i r : Letter) : (g2Basis K i) r = boolToK K (i == r) := by
  by_cases h : i = r
  · subst i; simp [g2Basis, boolToK]
  · simp [g2Basis, boolToK, Pi.basisFun_apply, h, Ne.symm h]

theorem coord_if (i j : I) (l r : Letter) :
    (if i = j then g2Basis K l else 0) r =
      boolToK K ((i == j) && (l == r)) := by
  by_cases h : i = j
  · subst j; simp [coord]
  · simp [h, boolToK]

variable [CharP K 2]

theorem br (a b r : Letter) :
    (g2RLie K).bracket (g2Basis K a) (g2Basis K b) r = boolToK K (g2StructB a b r) :=
  bracket_coord K a b r

theorem ef (i j : I) :
    (g2RLie K).bracket (g2Basis K (ei i)) (g2Basis K (fi j)) =
      g2Basis K (xi i j) + boolToK K (extra i j) • g2Basis K 1 := by
  funext r
  rw [br, ef_coeff, boolToK_xor, boolToK_and, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coord, coord]

def frame : Frame (g2RLie K) where
  e i := g2Basis K (ei i)
  f i := g2Basis K (fi i)
  ee i j := by funext r; rw [br, ee_coeff]; rfl
  ff i j := by funext r; rw [br, ff_coeff]; rfl
  xe i j k := by
    rw [ef, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    funext r
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, br, br, coord_if, coord_if,
      ← boolToK_and, ← boolToK_xor, ← boolToK_xor, xe_coeff]
  xf i j k := by
    rw [ef, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    funext r
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, br, br, coord_if, coord_if,
      ← boolToK_and, ← boolToK_xor, ← boolToK_xor, xf_coeff]
  diag := by
    rw [ef, ef, ef]
    change g2Basis K 1 + (0 : K) • g2Basis K 1 =
      g2Basis K 0 + (0 : K) • g2Basis K 1 + (g2Basis K 0 + (1 : K) • g2Basis K 1)
    rw [zero_smul, add_zero, add_zero, one_smul, ← add_assoc, CharTwo.twice K, zero_add]

theorem total : (frame K).Total := by
  intro S he hf hx
  have hm : ∀ r : Letter, g2Basis K r ∈ S := by
    intro r
    rcases covers r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i,j,rfl,h⟩
    · exact he i
    · exact hf i
    · have hv := hx i j
      change (g2RLie K).bracket (g2Basis K (ei i)) (g2Basis K (fi j)) ∈ S at hv
      rwa [ef, h, show boolToK K false = 0 by rfl, zero_smul, add_zero] at hv
  rw [eq_top_iff, ← (g2Basis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hm i

/-- It suffices to construct the six-vector presentation on the group's Lie algebra. -/
def toPsl4 {A : Type} [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (F : Frame (restrictedLieOfGroup G)) (ht : F.Total) (hd : Module.finrank K G.lie = 14) :
    LieIsoPsl4 G where
  equiv := (F.equiv (frame K) ht (total K) hd (finrank_g2Lie K)).trans
    (g2LieIso K).toLinearEquiv
  map_bracket u v := by
    rw [LinearEquiv.trans_apply, F.map_bracket]
    exact (g2LieIso K).map_bracket _ _

end
end CharTwo.AstraSprint.SL4.Concrete
