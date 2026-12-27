import RealizationBrackets
import RealizationPure

/-! # Which bracket words can contribute to one torus weight? -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M]
  {a b : F.P} {X : Module.End L M} (S : Operators d L M)

theorem projection (a : F.P) :
    ∃ p : Module.End L (Module.End L M), ∀ b Y, S.Shift b Y →
      p Y = if a = b then Y else 0 := by
  obtain ⟨e,w,he⟩ := S.pure_basis
  let q (i) := S.D (fun c => if w i+a = c then 1 else 0)
  let p : Module.End L (Module.End L M) :=
    { toFun X := e.constr L (fun i => q i (X (e i)))
      map_add' X Y := by
        apply e.ext
        intro j
        rw [Module.Basis.constr_basis,LinearMap.add_apply,map_add,LinearMap.add_apply,
          Module.Basis.constr_basis,Module.Basis.constr_basis]
      map_smul' c X := by
        apply e.ext
        intro j
        rw [Module.Basis.constr_basis,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,
          Module.Basis.constr_basis]
        rfl }
  refine ⟨p,fun b Y h => e.ext fun j => ?_⟩
  change e.constr L (fun i => q i (Y (e i))) (e j) = _
  rw [Module.Basis.constr_basis]
  unfold q
  rw [h _ _ (he j)]
  simp only [add_right_inj]
  split
  · rw [one_smul]
  rw [zero_smul,LinearMap.zero_apply]

theorem homogeneous (hx : X ∈ S.space) (hw : S.Shift a X)
    (V : Submodule L (Module.End L M))
    (hz : a = 0 → S.cartan ≤ V)
    (hp : ∀ Y, Nest S.rise a Y → Y ∈ V)
    (hn : ∀ Y, Nest S.fall (-a) Y → Y ∈ V) : X ∈ V := by
  obtain ⟨p,he⟩ := S.projection a
  have hf : p X = X := (he a X hw).trans (ite_eq_left rfl)
  rw [← hf]
  have aux (U : Set (Module.End L M)) (Y : Module.End L M) (hy : Y ∈ Submodule.span L U)
      (hu : ∀ z ∈ U, p z ∈ V) : p Y ∈ V :=
    (show Submodule.span L U ≤ V.comap p from Submodule.span_le.mpr hu) hy
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,ht,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,map_add]
  refine V.add_mem (V.add_mem (aux _ _ ht ?_) (aux _ _ hu ?_)) (aux _ _ hz' ?_)
  · rintro _ ⟨y,rfl⟩
    rw [he _ _ (S.H_shift y)]
    split
    · exact hz (by assumption) (S.H_mem y)
    exact V.zero_mem
  · rintro Y ⟨b,hb⟩
    rw [he _ _ (S.positive_shift hb)]
    split
    · subst b;exact hp _ hb
    exact V.zero_mem
  rintro Y ⟨b,hb⟩
  rw [he _ _ (S.negative_shift hb)]
  split
  · rename_i e
    exact hn Y ((neg_eq_iff_eq_neg.mpr e).symm ▸ hb)
  exact V.zero_mem

theorem positive_contribution (hp : d.PositiveHeights) (hx : X ∈ S.space) (hw : S.Shift a X)
    (hh : 0 < d.height a) (V : Submodule L (Module.End L M))
    (h : ∀ Y, Nest S.rise a Y → Y ≠ 0 → Y ∈ V) : X ∈ V := by
  refine S.homogeneous hx hw V (fun he => ?_) (fun Y hy => ?_) (fun Y hy => ?_)
  · rw [he,d.height_zero] at hh
    exact (lt_irrefl _ hh).elim
  · by_cases e : Y = 0
    · rw [e];exact V.zero_mem
    exact h Y hy e
  have ht := hy.positive hp
  rw [height,neg_pair] at ht
  unfold height at hh
  omega

theorem negative_contribution (hp : d.PositiveHeights) (hx : X ∈ S.space) (hw : S.Shift a X)
    (hh : d.height a < 0) (V : Submodule L (Module.End L M))
    (h : ∀ Y, Nest S.fall (-a) Y → Y ≠ 0 → Y ∈ V) : X ∈ V := by
  refine S.homogeneous hx hw V (fun he => ?_) (fun Y hy => ?_) (fun Y hy => ?_)
  · rw [he,d.height_zero] at hh
    exact (lt_irrefl _ hh).elim
  · exact (hh.not_ge (hy.positive hp).le).elim
  by_cases e : Y = 0
  · rw [e];exact V.zero_mem
  exact h Y hy e

theorem nonzero_height (hp : d.PositiveHeights) (hx : X ∈ S.space) (hw : S.Shift a X)
    (ha : a ≠ 0) (hn : X ≠ 0) : d.height a ≠ 0 := by
  intro hh
  apply hn
  apply (Submodule.mem_bot L).mp
  refine S.homogeneous hx hw _ (fun e => (ha e).elim) (fun Y hy => ?_) (fun Y hy => ?_)
  · exact (ne_of_gt (hy.positive hp) hh).elim
  have ht := hy.positive hp
  rw [height,neg_pair] at ht
  unfold height at hh
  omega

#print axioms homogeneous
#print axioms nonzero_height
end PhaseTwo.Manuscript.Forms.Construction.Operators
