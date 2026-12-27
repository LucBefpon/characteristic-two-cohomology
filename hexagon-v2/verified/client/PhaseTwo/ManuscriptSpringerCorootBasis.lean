import PhaseTwo.ManuscriptSpringerFormula
import PhaseTwo.ManuscriptPicardNatural

/-!
# Simple coroots and the integral character lattice
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

open CharTwo.PhaseTwo.AC

/-- The semisimple simply connected root datum convention. -/
def CorootBasis (d : F.Data) : Prop :=
  ∃ b : Module.Basis (Node d) ℤ F.Y, ∀ i : Node d, b i = d.coroot i.val

def evalLattice (a : Lattice r) : Lattice r →ₗ[ℤ] ℤ where
  toFun := Lattice.pair a
  map_add' x y := pair_add a x y
  map_smul' m x := Diagonal.right_smul a x m

theorem coordinates (h : CorootBasis d) : Function.Bijective (restriction d) := by
  obtain ⟨b,hb⟩ := h
  constructor
  · intro x y he
    have hh : evalLattice x = evalLattice y := by
      apply b.ext
      intro i
      rw [hb]
      exact congrFun he i
    funext j
    simpa only [evalLattice,LinearMap.coe_mk,AddHom.coe_mk,pair_unit] using
      DFunLike.congr_fun hh (unitVector j)
  intro u
  let f : F.Y →ₗ[ℤ] ℤ := b.constr ℤ u
  let x : F.P := fun j => f (unitVector j)
  have hh : evalLattice x = f := by
    apply (Pi.basisFun ℤ (Fin F.rank)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact pair_unit x i
  refine ⟨x,?_⟩
  funext i
  change evalLattice x (d.coroot i.val) = _
  rw [hh,← hb]
  exact b.constr_basis ℤ u i

theorem corootBasis_iff : CorootBasis d ↔ Function.Bijective (restriction d) := by
  refine ⟨coordinates,fun hc => ?_⟩
  let e := LinearEquiv.ofBijective (restriction d) hc
  let b := (Pi.basisFun ℤ (Node d)).map e.symm
  have h (i : Node d) (u : Node d → ℤ) : Lattice.pair (b i) (coSum d u) = u i := by
    rw [pair_coSum]
    have he : restriction d (b i) = Pi.single i 1 := by
      change e (b i) = _
      rw [show b = _ from rfl,Module.Basis.map_apply,e.apply_symm_apply,Pi.basisFun_apply]
    change ∑ j, u j * restriction d (b i) j = _
    rw [he]
    simp [Pi.single_apply]
  let f : (Node d → ℤ) →ₗ[ℤ] F.Y := ⟨⟨coSum d,coSum_add⟩,coSum_smul⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      funext i
      exact (h i u).symm.trans ((congrArg (Lattice.pair (b i)) huv).trans (h i v))
    intro y
    let u := fun i => Lattice.pair (b i) y
    have he : evalLattice (f u) = evalLattice y := by
      apply b.ext
      intro i
      change Lattice.pair (coSum d u) (b i) = Lattice.pair y (b i)
      simpa only [Lattice.pair,mul_comm,u] using h i u
    refine ⟨u,?_⟩
    funext i
    have hh := DFunLike.congr_fun he (unitVector i)
    exact (pair_unit (f u) i).symm.trans (hh.trans (pair_unit y i))
  refine ⟨(Pi.basisFun ℤ (Node d)).map (LinearEquiv.ofBijective f hf),fun i => ?_⟩
  rw [Module.Basis.map_apply,Pi.basisFun_apply]
  change coSum d (Pi.single i 1) = _
  rw [coSum_single,one_smul]

end
end PhaseTwo.ManuscriptSpringer
