import CharTwo.LocalTorusConnected
import CharTwo.SymbolTorusRank
import CharTwo.SymbolTorusVelocity

/-!
# Maximal embedded tori

A Laurent family with all the inverse coordinates regular is closed.
The tangent dimension bounds the rank, and the density criterion for
torus lines proves that comparable tori of equal rank coincide.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r s : ℕ} {H : Subgroup (G.Point K)}

def LaurentFamily (τ : TorusPoints K r →* G.Point K) : Prop :=
  ∀ a : A, ∃ (S : Finset (Lattice r)) (c : Lattice r → K),
    ∀ t, (τ t).eval a = ∑ i ∈ S, c i * (character i t : K)

theorem closed_of_coordinates (τ : TorusPoints K r →* G.Point K)
    (reg : LaurentFamily τ) (coord : ∀ i : Fin r, ∃ a : A, ∀ t, (τ t).eval a = (t i : K)) :
    G.Closed (τ.range : Set (G.Point K)) := by
  classical
  intro g hg
  by_contra hn
  have he (a b : A) (h : ∀ t, (τ t).eval a = (τ t).eval b) : g.eval a = g.eval b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    by_contra hz
    apply hn
    refine ⟨fun x => x.eval (a-b),⟨1,fun _ => a-b,fun _ => 1,fun x => ?_⟩,hz,?_⟩
    · simp
    rintro _ ⟨t,rfl⟩
    dsimp only
    rw [map_sub,h,sub_self]
  choose x hx using coord
  have hi (i : Fin r) (t : TorusPoints K r) : (τ t).eval (G.σ (x i)) = ((t i)⁻¹ : Kˣ) := by
    rw [← Point.inv_eval,← map_inv,hx]
    rfl
  have hu (i : Fin r) : g.eval (x i) * g.eval (G.σ (x i)) = 1 := by
    rw [← map_mul,← map_one g.eval]
    apply he
    intro t
    rw [map_mul,hx,hi,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
  let z : TorusPoints K r := fun i =>
    ⟨g.eval (x i),g.eval (G.σ (x i)),hu i,(mul_comm _ _).trans (hu i)⟩
  have lift (a : Lattice r) (i : Fin r) : ∃ b : A,
      (∀ t, (τ t).eval b = ((t i) ^ (a i) : Kˣ)) ∧ g.eval b = ((z i) ^ (a i) : Kˣ) := by
    rcases le_total 0 (a i) with hi'|hi'
    · refine ⟨x i ^ (a i).natAbs,fun t => ?_,?_⟩
      · rw [map_pow,hx,← Units.val_pow_eq_pow_val,← zpow_natCast,Int.natAbs_of_nonneg hi']
      rw [map_pow,show g.eval (x i) = (z i : K) from rfl,← Units.val_pow_eq_pow_val,
        ← zpow_natCast,Int.natAbs_of_nonneg hi']
    refine ⟨G.σ (x i) ^ (a i).natAbs,fun t => ?_,?_⟩
    · rw [map_pow,hi,← Units.val_pow_eq_pow_val,← zpow_natCast,Int.natCast_natAbs,
        abs_of_nonpos hi',zpow_neg,inv_zpow,inv_inv]
    rw [map_pow,show g.eval (G.σ (x i)) = ((z i)⁻¹ : Kˣ) from rfl,← Units.val_pow_eq_pow_val,
      ← zpow_natCast,Int.natCast_natAbs,abs_of_nonpos hi',zpow_neg,inv_zpow,inv_inv]
  choose b hb hg' using lift
  apply hg
  refine ⟨z,Point.ext (AlgHom.ext fun a => ?_)⟩
  obtain ⟨S,c,hc⟩ := reg a
  let u := ∑ j ∈ S, c j • ∏ i, b j i
  have hh (t : TorusPoints K r) : (τ t).eval a = (τ t).eval u := by
    simp only [hc,u,map_sum,map_smul,map_prod,hb,smul_eq_mul,character,Units.coe_prod]
  rw [he a u hh,hc]
  simp only [u,map_sum,map_smul,map_prod,hg',smul_eq_mul,character,Units.coe_prod]

def ofCoordinates (τ : TorusPoints K r →* G.Point K)
    (reg : LaurentFamily τ) (coord : ∀ i : Fin r, ∃ a : A, ∀ t, (τ t).eval a = (t i : K)) :
    G.Torus r := ⟨τ,closed_of_coordinates τ reg coord,reg,coord⟩

def trivial (G : AffineGroup K A) : G.Torus 0 :=
  ofCoordinates 1 (fun a => ⟨{0},fun _ => G.ε a,fun _ => by
    rw [Finset.sum_singleton,character_zero,Units.val_one,mul_one];rfl⟩) (fun i => Fin.elim0 i)

structure MaximalIn (T : G.Torus r) (H : Subgroup (G.Point K)) : Prop where
  le : T.τ.range ≤ H
  maximal : ∀ {l : ℕ} (S : G.Torus l), T.τ.range ≤ S.τ.range → S.τ.range ≤ H →
    S.τ.range = T.τ.range

theorem maximal_iff (T : G.Torus r) : T.Maximal ↔ T.MaximalIn ⊤ :=
  ⟨fun h => ⟨le_top, fun S hs _ => h S hs⟩,fun h _ S hs => h.maximal S hs le_top⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem range_eq_of_rank {T : G.Torus r} {S : G.Torus s}
    (h : T.τ.range ≤ S.τ.range) (h' : s ≤ r) : S.τ.range = T.τ.range := by
  let := G.finite_lie
  have hl : subgroupLie T.τ.range ≤ subgroupLie S.τ.range :=
    fun _ hx a ha => hx a fun _ ht => ha _ (h ht)
  have he := Submodule.eq_of_le_of_finrank_le hl (by rw [T.lie_rank,S.lie_rank];exact h')
  have hd : SubgroupDirections S.τ.range (T.τ.range : Set (G.Point K)) := by
    refine ⟨h,fun v hv => ⟨_,T.line_velocity (show v ∈ subgroupLie T.τ.range by rwa [he]),
      fun _ => ⟨_,rfl⟩⟩⟩
  exact le_antisymm (hd.subset S.connected_points T.closed (Set.Subset.refl _)) h

theorem exists_maximal_in (H : Subgroup (G.Point K)) :
    ∃ r, ∃ T : G.Torus r, T.MaximalIn H := by
  classical
  let := G.finite_lie
  let R := (Finset.range (Module.finrank K G.lie + 1)).filter
    (fun r => ∃ T : G.Torus r, T.τ.range ≤ H)
  have hR (s : ℕ) (S : G.Torus s) (h : S.τ.range ≤ H) : s ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),S,h⟩
    rw [← S.lie_rank]
    exact Submodule.finrank_le _
  have hn : R.Nonempty := ⟨0,hR 0 (trivial G) (by
    rintro _ ⟨_,rfl⟩
    exact H.one_mem)⟩
  obtain ⟨T,hT⟩ := (Finset.mem_filter.mp (R.max'_mem hn)).2
  refine ⟨_,T,hT,fun S h h' => ?_⟩
  exact range_eq_of_rank h (Finset.le_max' _ _ (hR _ S h'))

theorem exists_maximal (G : AffineGroup K A) : ∃ r, ∃ T : G.Torus r, T.Maximal := by
  obtain ⟨r,T,hT⟩ := exists_maximal_in (⊤ : Subgroup (G.Point K))
  exact ⟨r,T,T.maximal_iff.mpr hT⟩

end CharTwo.AffineGroup.Torus
