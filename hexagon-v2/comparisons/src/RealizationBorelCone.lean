import RealizationCotangent
import CharTwo.Intersection
import CharTwo.SymbolRelativeDensity

/-! # The weights on a connected Borel are in the negative root monoid

Iterate the linear weight constraint in successive powers of the
augmentation ideal and separate in the coordinate domain of the Borel.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {x y : B}
  [Infinite L] [Algebra.FiniteType L B]

omit [Infinite L] in
theorem relativeSeparation {C : Subgroup (H.Point L)} (hc : H.Connected (C : Set (H.Point L)))
    {z : B} (hz : ∀ n : ℕ, z ∈ H.m ^ n ⊔ vanishIdeal (C : Set (H.Point L))) :
    z ∈ vanishIdeal (C : Set (H.Point L)) := by
  let := Algebra.FiniteType.isNoetherianRing L B
  let I := vanishIdeal (C : Set (H.Point L))
  let : I.IsPrime := hc.prime
  let q := Ideal.Quotient.mk I
  let m := H.m.map q
  have hn : m ≠ ⊤ := by
    intro he
    obtain ⟨a,ha,ha'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (m.eq_top_iff_one.mp he)
    have ht : a-1 ∈ I := Ideal.Quotient.eq.mp (ha'.trans (map_one q).symm)
    have h1 : 1 ∈ H.m := by simpa only [sub_sub_cancel] using H.m.sub_mem ha (vanishIdeal_le C ht)
    exact one_ne_zero ((map_one H.ε).symm.trans ((H.mem_m _).mp h1))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply CharTwo.adic_separated m hn
  intro n
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hz n)
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero]
  unfold m
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

omit [Infinite L] [Algebra.FiniteType L B] in
theorem productStep (I J : Ideal B) {n : ℕ}
    (hx : x ∈ J^n ⊔ I) (hy : y ∈ J) : x*y ∈ J^(n+1) ⊔ I := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [pow_succ,add_mul]
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mul_mem_mul ha hy,_,I.mul_mem_right _ hb,rfl⟩

theorem borelOrder (E : D.Data) (n : ℕ) {a : D.P}
    (hn : -a ∉ AddSubmonoid.closure (E.roots : Set D.P))
    (hx : x ∈ D.T.testWeights.eig H.diagonal a) :
    x ∈ H.m ^ n ⊔ vanishIdeal (D.plus : Set (H.Point L)) := by
  let s := D.T.diagonal_split
  let I := vanishIdeal (D.plus : Set (H.Point L))
  induction n generalizing x a with
  | zero => rw [pow_zero,Ideal.one_eq_top,top_sup_eq];exact Submodule.mem_top
  | succ n ih =>
    have ha : a ≠ 0 := fun h => hn (by rw [h,neg_zero]; exact AddSubmonoid.zero_mem _)
    have h₁ := borelCotangent E ha (fun h => hn (AddSubmonoid.subset_closure h)) hx
    have hprod {i j : D.P} {u v : B} (hu : u ∈ H.m) (hv : v ∈ H.m)
        (hi : u ∈ D.T.testWeights.eig H.diagonal i) (hj : v ∈ D.T.testWeights.eig H.diagonal j) :
        s.proj a (u*v) ∈ H.m ^ (n+1) ⊔ I := by
      by_cases he : a = i+j
      · rw [he,s.proj_same (diagonalMul hi hj)]
        by_cases h : -i ∈ AddSubmonoid.closure (E.roots : Set D.P)
        · have hk : -j ∉ AddSubmonoid.closure (E.roots : Set D.P) := by
            intro hk
            apply hn
            rw [he,neg_add]
            exact AddSubmonoid.add_mem _ h hk
          rw [mul_comm]
          exact productStep I H.m (ih hk hj) hu
        exact productStep I H.m (ih h hi) hv
      rw [s.proj_other he (diagonalMul hi hj)]
      exact Submodule.zero_mem _
    have hs {u : B} (hu : u ∈ H.m ^ 2) : s.proj a u ∈ H.m ^ (n+1) ⊔ I := by
      rw [pow_two] at hu
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro y hy z hz
        rw [← s.sum_proj y,← s.sum_proj z]
        rw [Finset.sum_mul,map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [Finset.mul_sum,map_sum]
        exact Submodule.sum_mem _ fun j _ => hprod (diagonalAugProj D.T hy i)
          (diagonalAugProj D.T hz j) (s.weight_proj _ _) (s.weight_proj _ _)
      intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h₁
    rw [← s.proj_same hx,← he,map_add]
    exact Submodule.add_mem _ (hs hu) ((show I ≤ H.m ^ (n+1) ⊔ I from le_sup_right) (diagonalIdealProj D.torus_plus hv a))

theorem borelCone (E : D.Data) {a : D.P} (hx : x ∈ D.T.testWeights.eig H.diagonal a)
    {g : H.Point L} (hg : g ∈ D.plus) (hne : g.eval x ≠ 0) :
    -a ∈ AddSubmonoid.closure (E.roots : Set D.P) := by
  by_contra hn
  exact hne (relativeSeparation D.positive.1.2.1 (fun n => borelOrder E n hn hx) g hg)

#print axioms borelCone
end PhaseTwo.Manuscript.Forms.Realization
