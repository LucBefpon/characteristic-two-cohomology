import PhaseTwo.GaloisFiltrationSingle

/-! # Detection of an orbit by its symbol in the prescribed bidegree -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open scoped Classical

/-- Detection uses a homogeneous representative in the given submodule. -/
def Columns.Seen (P : Submodule K R) (a : r.s.Index) : Prop :=
  ∃ x : U.space (r.height a), x.val ∈ D (r.degree a) ∧ x.val ∈ P ∧
    r.s.projection a (U.term (r.height a) x) ≠ 0

theorem Columns.seen_mono {P Q : Submodule K R} (h : P ≤ Q) {a : r.s.Index} :
    r.Seen P a → r.Seen Q a := by
  rintro ⟨x,hx,hp,hn⟩
  exact ⟨x,hx,h hp,hn⟩

theorem Columns.nonzero {a : r.s.Index} {x : U.space (r.height a)}
    (hn : r.s.projection a (U.term (r.height a) x) ≠ 0) : x.val ≠ 0 := by
  intro hz
  apply hn
  rw [show x = 0 from Subtype.ext hz,map_zero,map_zero]

theorem Columns.unseen (a : r.s.Index) : ¬ r.Seen ⊥ a := by
  rintro ⟨x,_,hx,hn⟩
  exact r.nonzero hn ((Submodule.mem_bot K).mp hx)

theorem Columns.seen_degree (a : r.s.Index) : r.Seen (D (r.degree a)) a := by
  obtain ⟨x,hx,hz,hn⟩ := r.pure a
  exact ⟨x,hx,hx,by rwa [(r.s.mem_piece _ _).mp hz]⟩

include b

theorem Basis.degree_eq {q p : ℕ} {x : R} (hx : x ∈ D q) (hy : x ∈ D p) (hn : x ≠ 0) :
    q = p := by
  rcases lt_trichotomy q p with h|h|h
  · exact (hn ((b.sum.fixes p x hy).symm.trans (LinearMap.mem_ker.mp (b.sum.lower p q h hx)))).elim
  · exact h
  exact (hn ((b.sum.fixes q x hx).symm.trans (LinearMap.mem_ker.mp (b.sum.lower q p h hy)))).elim

theorem Columns.seen_degree_iff (a : r.s.Index) (q : ℕ) :
    r.Seen (D q) a ↔ r.degree a = q := by
  constructor
  · rintro ⟨x,hx,hy,hn⟩
    exact b.degree_eq hx hy (r.nonzero hn)
  rintro rfl
  exact r.seen_degree a

theorem Columns.seen_cut (q : ℕ) (m : ℤ) (S : Finset r.s.Index) (a : r.s.Index) :
    r.Seen (r.cut q m S) a ↔
      r.degree a = q ∧ (r.height a < m ∨ (r.height a = m ∧ a ∈ S)) := by
  constructor
  · rintro ⟨x,hx,⟨hy,hm,hc⟩,hn⟩
    refine ⟨b.degree_eq hx hy (r.nonzero hn),?_⟩
    rcases lt_trichotomy (r.height a) m with h|rfl|h
    · exact Or.inl h
    · exact Or.inr ⟨rfl,Classical.byContradiction (fun ha => hn (hc a ha))⟩
    apply (hn _).elim
    rw [(U.term_zero_iff x).mpr (U.mono (show m ≤ r.height a - 1 by omega) hm),map_zero]
  rintro ⟨rfl,h⟩
  obtain ⟨x,hx,hz,hn⟩ := r.pure a
  refine ⟨x,hx,?_,by rwa [(r.s.mem_piece _ _).mp hz]⟩
  rcases h with h|⟨rfl,h⟩
  · exact r.level_le _ _ S ⟨hx,U.mono (show r.height a ≤ m-1 by omega) x.property⟩
  exact r.pure_cut hx hz h

end PhaseTwo.GaloisFiltration
