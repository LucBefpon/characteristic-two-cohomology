import CharTwo.VertexTorusInclude
import CharTwo.LocalTorusDiagonal

/-!
# Powers of elements centralizing a maximal torus

A diagonal cocharacter can be adjusted by one in the given torus,
using the integral lifts of its coordinates. If a nonzero complementary
direction remained, its primitive division would give a larger torus.
The finitely many possible short relation systems therefore provide
one exponent, uniform even as the diagonalizing basis varies.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r : ℕ}
    {π : Action K (G.Point K) V} {b b' : Module.Basis (Fin n) K V}
    {H : Subgroup (G.Point K)} {T : G.Torus r}

namespace InBasis

variable (e : InBasis π b' T) (M : MatrixModel π b)

theorem mem (e : InBasis π b' T) (v : TorusPoints K r) :
    e.t v ∈ diagonalGroup π b' T.τ.range := ⟨_,⟨v,rfl⟩,e.eval _⟩

theorem mem_of_le (e : InBasis π b' T) (h : T.τ.range ≤ H) (v : TorusPoints K r) :
    e.t v ∈ diagonalGroup π b' H := ⟨_,h ⟨v,rfl⟩,e.eval _⟩

include e M

theorem extra_mem [Infinite K] (h : T.MaximalIn H)
    (l : Fin r → Lattice n) (hl : ∀ i u, character (l i) (e.t u) = u i)
    (w z : Lattice n) (hz : Lattice.pair z w = 1) (hw : ∀ i, Lattice.pair (l i) w = 0)
    (hx : ∀ u, cocharacter w u ∈ diagonalGroup π b' H) (u : Kˣ) :
    cocharacter w u ∈ diagonalGroup π b' T.τ.range := by
  have hf (v : TorusPoints K (r+1)) : e.extra w v ∈ diagonalGroup π b' H :=
    Subgroup.mul_mem _ (hx _) (e.mem_of_le h.le _)
  obtain ⟨S,hs,he⟩ := M.realize b' _ hf (e.extra_character M w)
    (e.extra_coordinates M l hl w z hz hw)
  have f (x : Kˣ) (v : TorusPoints K r) :
      π (S.τ (Fin.cons x v)) = diagonal b' (cocharacter w x * e.t v) := by
    rw [he,extra_apply,Fin.cons_zero,Fin.tail_cons]
  have hh : T.τ.range ≤ S.τ.range := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Fin.cons 1 v,M.injective ?_⟩
    rw [f,e.eval,show cocharacter w (1:Kˣ) = 1 by funext i;simp [cocharacter],one_mul]
  refine ⟨S.τ (Fin.cons u 1),?_,by rw [f,map_one,mul_one]⟩
  rw [← h.maximal S hh hs]
  exact ⟨_,rfl⟩

theorem image_line [Infinite K] (v : Lattice r) :
    ∃ w : Lattice n, ∀ z : Kˣ, cocharacter w z = e.t (cocharacter v z) := by
  choose a ha using fun i : Fin n => M.weight e (unitVector i)
  refine ⟨fun i => Lattice.pair (a i) v,fun z => funext fun i => ?_⟩
  change z ^ Lattice.pair (a i) v = _
  rw [← character_pair,← ha]
  exact Units.ext (mon_unit _ _)

theorem line_mem [IsAlgClosed K] (h : T.MaximalIn H) (v : Lattice n)
    (hv : ∀ z, cocharacter v z ∈ diagonalGroup π b' H) (z : Kˣ) :
    cocharacter v z ∈ diagonalGroup π b' T.τ.range := by
  choose l hl using M.split_coordinate e
  let u : Lattice r := fun i => Lattice.pair (l i) v
  obtain ⟨v₀,h₀⟩ := e.image_line M u
  have he (x : Kˣ) :
      cocharacter (v-v₀) x = cocharacter v x * (e.t (cocharacter u x))⁻¹ := by
    rw [← h₀]
    funext i
    simp only [cocharacter,Pi.sub_apply,zpow_sub,Pi.mul_apply,Pi.inv_apply]
  by_cases hn : v - v₀ = 0
  · rw [sub_eq_zero.mp hn,h₀]
    exact e.mem _
  obtain ⟨m,w,a,hm,hw,ha⟩ := primitive hn
  have hp (i : Fin r) : Lattice.pair (l i) w = 0 := by
    have h' : Lattice.pair (l i) (v-v₀) = 0 := by
      apply powers_separate (K := K)
      intro x
      rw [← character_pair,he,character_mul,character_inv,hl,character_pair]
      exact mul_inv_cancel _
    rw [hw,right_smul] at h'
    exact (mul_eq_zero.mp h').resolve_left hm
  have hx (x : Kˣ) : cocharacter (m • w) x ∈ diagonalGroup π b' H := by
    rw [← hw,he]
    exact Subgroup.mul_mem _ (hv _) (Subgroup.inv_mem _ (e.mem_of_le h.le _))
  have hi : cocharacter (v-v₀) z ∈ diagonalGroup π b' T.τ.range := by
    rw [hw,cocharacter_smul]
    exact e.extra_mem M h l hl w a ha hp (of_smul hm hx) _
  rw [he] at hi
  simpa only [inv_mul_cancel_right] using
    (diagonalGroup π b' T.τ.range).mul_mem hi (e.mem (cocharacter u z))

end InBasis

variable [IsAlgClosed K]

theorem MatrixModel.diagonal_power (M : MatrixModel π b)
    (h : T.MaximalIn H) (hc : G.Closed (H : Set (G.Point K))) :
    ∃ m : ℕ, 0 < m ∧ ∀ b' : Module.Basis (Fin n) K V, InBasis π b' T →
      ∀ z ∈ diagonalGroup π b' H, z^m ∈ diagonalGroup π b' T.τ.range := by
  classical
  obtain ⟨E,hE⟩ := M.uniform_relations hc
  obtain ⟨m,hm,hp⟩ := uniform_exponent K (Finset.image₂ (·-·) E E)
  refine ⟨m,hm,fun b' e z hz =>
    hp (shortRelations (diagonalGroup π b' H) E) (Finset.filter_subset _ _) _ ?_ z
      (solves_short hz E)⟩
  intro v hv
  apply e.line_mem M h v
  intro x
  apply hE
  intro i hi
  rw [character_pair,hv i hi,zpow_zero]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem MaximalIn.power (h : T.MaximalIn H) (sep : G.separating)
    (hc : G.Closed (H : Set (G.Point K))) :
    ∃ m : ℕ, 0 < m ∧ ∀ c ∈ H, c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)) →
      c^m ∈ T.τ.range := by
  obtain ⟨W,π,n,b,⟨M⟩⟩ := MatrixModel.exists_model G sep
  obtain ⟨k,hk⟩ := T.diagonalize π b M.reg
  obtain ⟨m,hm,hp⟩ := M.diagonal_power h hc
  refine ⟨2^k*m,Nat.mul_pos (pow_pos (by decide) _) hm,fun c hH ht => ?_⟩
  obtain ⟨b',ht',z,hz⟩ := hk c ht
  obtain ⟨e⟩ := inBasis_of ht'
  obtain ⟨g,hg,he⟩ := hp b' e z ⟨_,H.pow_mem hH _,hz⟩
  have hh : c^(2^k*m : ℕ) = g := M.injective (by rw [he,pow_mul,map_pow,hz,map_pow])
  rwa [hh]

theorem power (T : G.Torus r) (h : T.Maximal) (sep : G.separating) :
    ∃ m : ℕ, 0 < m ∧ ∀ c ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)),
      c^m ∈ T.τ.range := by
  obtain ⟨m,hm,hp⟩ := (T.maximal_iff.mp h).power sep (fun _ hx => (hx (Subgroup.mem_top _)).elim)
  exact ⟨m,hm,fun c => hp c (Subgroup.mem_top _)⟩

end CharTwo.AffineGroup.Torus
