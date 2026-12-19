import CharTwo.BarExt

/-!
# Homogeneous maps modulo homogeneous homotopy

Using total chain maps does not identify any additional homogeneous
classes. Any nullhomotopic chain map of degree `q` admits a homotopy of
degree `q-1`, including at `q=0`.
-/
namespace CharTwo.Bar.Resolution
noncomputable section

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- For `q=0` the homotopy lowers degree by one, so it kills the
zeroth term. For positive `q` it raises degree by `q-1`. -/
def HomotopyDegree (S : E ε) : ℕ → Prop
  | 0 => Relative ε S 0
  | q+1 => Raises ε S q

theorem relative_succ {S : E ε} {q : ℕ} (h : Relative ε S (q+1)) : Raises ε S q := by
  intro n x hx
  cases n with
  | zero => rw [h.1 x hx]; exact Submodule.zero_mem _
  | succ n =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact h.2 n x hx

variable [CharP K 2] [Module.Finite K A]

theorem homogeneous_null {q : ℕ} {F : E ε} (hc : diff ε F = 0) (hg : Raises ε F q)
    (hb : ∃ S, diff ε S = F) :
    ∃ T, HomotopyDegree ε T q ∧ diff ε T = F := by
  obtain ⟨S, hS⟩ := hb
  have hbase : d K (V ε) (base ε S) = base ε F := by rw [← base_diff, hS]
  have hq := base_mem ε hg
  obtain ⟨R, hR, hRel⟩ := homotopic_lift ε hc
  cases q with
  | zero =>
    have hzero : base ε F = 0 := by
      rw [← part_same hq, ← hbase, part_zero_d]
    rw [hzero, map_zero, sub_zero] at hR
    exact ⟨R, hRel 0 hg, hR⟩
  | succ q =>
    let g := part K (V ε) q (base ε S)
    have hd : d K (V ε) g = base ε F := by
      rw [show g = _ from rfl, d_part, hbase, part_same hq]
    refine ⟨R + lift ε g, ?_, ?_⟩
    · change Raises ε _ q
      intro n x hx
      exact (term ε _).add_mem (relative_succ ε (hRel _ hg) n x hx)
        (lift_degree ε (part_mem q (base ε S)) n x hx)
    · rw [map_add, hR, diff_lift, hd, sub_add_cancel]

/-- The quotient relation on homogeneous endomorphisms is the ordinary
graded chain homotopy relation in the injective resolution. -/
theorem homogeneous_class_iff {q : ℕ} (F G : chainMaps ε)
    (hf : Raises ε F.val q) (hg : Raises ε G.val q) :
    homotopyClass ε F = homotopyClass ε G ↔
      ∃ S, HomotopyDegree ε S q ∧ ∀ x, δ ε (S x) + S (δ ε x) = F.val x - G.val x := by
  rw [class_eq_iff]
  constructor
  · intro h
    have hc : diff ε (F.val - G.val) = 0 := by
      rw [map_sub, diff_chainMap, diff_chainMap, sub_zero]
    obtain ⟨S, hq, hS⟩ := homogeneous_null ε hc (raises_sub ε hf hg) h
    exact ⟨S, hq, fun x => LinearMap.congr_fun hS x⟩
  · rintro ⟨S, _, hS⟩
    exact ⟨S, LinearMap.ext hS⟩

end
end CharTwo.Bar.Resolution
