import PhaseTwo.CartanCommutant
import PhaseTwo.CartanPiece

/-! # Canonical indexing over the original field by minimal equivariant idempotents -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
    (X : G.AlgebraAction R) (J : ℤ → Submodule K R)

abbrev Label := {T : Module.End K R // GaloisBlock.System.Minimal (endomorphisms X J) T}

variable {X J}

def part (b : Label X J) := LinearMap.range b.val

theorem nontrivial_part (b : Label X J) : part b ≠ ⊥ :=
  fun h => b.property.2.2.1 (LinearMap.range_eq_bot.mp h)

theorem fixed (b : Label X J) (x : R) : x ∈ part b ↔ b.val x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun b.property.2.1 y
  exact fun h => ⟨x,h⟩

theorem equivariant (b : Label X J) : X.rep.Intertwines X.rep b.val :=
  (mem_endomorphisms X J b.val).mp b.property.1 |>.1

theorem stable (b : Label X J) : X.rep.CoeffStable (part b) := by
  rintro v _ ⟨x,rfl⟩
  exact ⟨_,((Bar.FiniteGroup.intertwines_all _ _ _).mp (equivariant b) v x).symm⟩

variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {P : ℕ → Submodule K R}
namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]

def labels : (u.system red hs).Index ≃ Label X J :=
  Equiv.ofBijective (fun a => ⟨(u.system red hs).projection a,u.minimal_projection red hs a⟩)
    (by
      constructor
      · intro a b he
        have e := congrArg Subtype.val he
        have h := (u.minimal red hs _).mp (u.minimal_projection red hs a)
        exact h.unique rfl e
      intro b
      obtain ⟨a,ha,_⟩ := (u.minimal red hs b.val).mp b.property
      exact ⟨a,Subtype.ext ha.symm⟩)

theorem labels_val (a : (u.system red hs).Index) :
    (u.labels red hs a).val = (u.system red hs).projection a := rfl

theorem part_labels (a : (u.system red hs).Index) :
    part (u.labels red hs a) = (u.system red hs).piece a := rfl

include red hs u in
theorem components (x : R) :
    (Function.support fun b : Label X J => b.val x).Finite := by
  refine (((u.system red hs).projection_finite x).image (u.labels red hs)).subset ?_
  intro b hb
  obtain ⟨a,rfl⟩ := (u.labels red hs).surjective b
  exact ⟨a,hb,rfl⟩

end Chart
end
end PhaseTwo.WeightBlock
