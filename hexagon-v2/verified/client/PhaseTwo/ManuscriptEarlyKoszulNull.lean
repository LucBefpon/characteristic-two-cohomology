import PhaseTwo.ManuscriptEarlyKoszulMatrix

/-! # Homotopies for multiplication by positive-degree sections -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

def Leads (n : ℕ) (f : Arrow R X Y) (g : Arrow R Y Z) : Prop :=
  ∀ a, (n : ℤ) < size a → ∀ y ∈ cycles g R.reg a,
    ∃ x ∈ rows R.reg X a, f.act A x = y

def Splits (g : Arrow R Y Z) (u : A) (a : D I) (l : Z.idx → Y.idx → A) : Prop :=
  (∀ i, l i ∈ rows R.reg Y (Z.deg i+a)) ∧
    ∀ i, g.act A (action l A (g.col i)) = u • g.col i

theorem Leads.lift {u : A} (hu : u ∈ R a) (ha : 0 < size a) (hg : Stage R n g)
    (hf : Leads n f g) {l : Z.idx → Y.idx → A} (hl : Splits g u a l) :
    ∃ p : Y.idx → X.idx → A, (∀ i, p i ∈ rows R.reg X (Y.deg i+a)) ∧
      ∀ i, f.act A (p i) = u • Pi.single i 1 - action l A (g.col i) := by
  have H (i : Y.idx) : ∃ x ∈ rows R.reg X (Y.deg i+a),
      f.act A x = u • Pi.single i 1 - action l A (g.col i) := by
    apply hf _ (by rw [map_add,hg.pure i];omega)
    apply cycles_iff.mpr
    constructor
    · have hv : Pi.single i 1 ∈ rows R.reg Y (Y.deg i) :=
        rows_single _ i (by rw [sub_self];exact R.unit)
      refine Submodule.sub_mem _ ?_ (action_rows hl.1 (g.mem i))
      rw [add_comm]
      exact rows_smul hu hv
    · rw [map_sub,map_smul,g.basis,hl.2 i,sub_self]
  choose p hp he using H
  exact ⟨p,hp,he⟩

theorem Stage.splits {u : A} (hu : u ∈ R a) (ha : 0 < size a) (hf : Stage R n f) :
    ∃ p : Y.idx → X.idx → A, Splits f u a p := by
  induction hf with
  | start =>
    exact ⟨0,fun _ => Submodule.zero_mem _,fun _ => by rw [Arrow.zero_apply];exact (smul_zero _).symm⟩
  | @step m X Y Z g f prev _ cols lift _ ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨p,hp,he⟩ := Leads.lift hu ha prev lift hl
    refine ⟨p,hp,fun i => ?_⟩
    change action f.col A (action p A (f.col i)) = _
    rw [action_homotopy f.col u l p he,(cycles_iff.mp (cols i)).2,map_zero,sub_zero]

variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

theorem Leads.positive {u : A} (hu : u ∈ R b) (hb : 0 < size b) (hg : Stage R n g)
    (hf : Leads n f g) {M : Parts R B} {y : Y.idx → B} (hy : y ∈ cycles g M a) :
    ∃ x ∈ rows M X (a+b), f.act B x = u • y := by
  obtain ⟨l,hl⟩ := Stage.splits hu hb hg
  obtain ⟨p,hp,he⟩ := Leads.lift hu hb hg hf hl
  refine ⟨action p B y,action_rows hp (cycles_iff.mp hy).1,?_⟩
  change action f.col B (action p B y) = _
  rw [action_homotopy f.col u l p he,(cycles_iff.mp hy).2,map_zero,sub_zero]

end
end PhaseTwo.Manuscript.Koszul
