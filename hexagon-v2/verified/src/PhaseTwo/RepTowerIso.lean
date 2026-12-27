import PhaseTwo.RepTowerConnect
import CharTwo.ChangeCoordinates

/-!
# Two affine group quotients with the same Hopf subalgebra
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}

open scoped TensorProduct

theorem tower_hom_ext {f g : G.Hom Q} (h : ∀ b, f.pull b = g.pull b) : f = g := by
  have he := AlgHom.ext h
  cases f
  cases g
  cases he
  rfl

theorem tower_factor (π : G.Hom Q) (σ : G.Hom N)
    (hi : Function.Injective π.pull) (hle : σ.pull.range ≤ π.pull.range) :
    ∃ f : Q.Hom N, f.comp π = σ := by
  let j := AlgEquiv.ofInjective π.pull hi
  let a := j.symm.toAlgHom.comp
    (σ.pull.codRestrict π.pull.range fun c => hle ⟨c,rfl⟩)
  have he (c) : π.pull (a c) = σ.pull c := congrArg Subtype.val (j.apply_symm_apply _)
  have hh (c) : Q.Δ (a c) = Algebra.TensorProduct.map a a (N.Δ c) := by
    apply PGL2.tensor_injective (f := π.pull) (g := π.pull) hi hi
    rw [← π.comul,he,σ.comul]
    generalize N.Δ c = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul,he,he]
  exact ⟨Hom.ofComul a hh,tower_hom_ext he⟩

theorem tower_iso (π : G.Hom Q) (σ : G.Hom N)
    (hi : Function.Injective π.pull) (hj : Function.Injective σ.pull)
    (he : π.pull.range = σ.pull.range) :
    ∃ f : Q.Isomorphism N, f.hom.comp π = σ := by
  obtain ⟨f,hf⟩ := tower_factor π σ hi he.ge
  obtain ⟨g,hg⟩ := tower_factor σ π hj he.le
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply tower_hom_ext
    intro b
    apply hi
    change (f.comp π).pull (g.pull b) = π.pull b
    rw [hf,← Hom.comp_pull,hg]
  apply tower_hom_ext
  intro c
  apply hj
  change (g.comp σ).pull (f.pull c) = σ.pull c
  rw [hg,← Hom.comp_pull,hf]


end PhaseTwo.Rep
