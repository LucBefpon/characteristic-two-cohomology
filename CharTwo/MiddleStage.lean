import CharTwo.MiddleLift

/-!
# Detecting the two-sided stages on the cell

We descend through the existing exhaustive tower using the kernel
criterion at each top row. Agreement of induced sections on U gives
agreement on the whole group by the opposite cell.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


include q in
theorem on_upper {l r : G.Point K → K} (hl : l ∈ G.Induced d.weights a)
    (hr : r ∈ G.Induced d.weights a) (he : ∀ u ∈ F.U, l u⁻¹ = r u⁻¹) : l = r := by
  apply sub_eq_zero.mp
  apply q.big.oppositeCell _ (Submodule.sub_mem _ hl.1 hr.1)
  intro u hu t ht v hv
  rw [Pi.sub_apply,hl.2.1 _ _ hv,hr.2.1 _ _ hv,hl.2.2 _ _ ht,hr.2.2 _ _ ht,
    he u hu,sub_self]

theorem middle_height (a : F.P) :
    q.cell.weights.ht (a,-d.w₀ a) = 2 * d.properHeight a := by
  change d.properHeight a + d.properHeight (-d.w₀ a) = _
  rw [q.expansion.proper_star (q.opposes.reverses q.representative),two_mul]

theorem middle_induced {f : A}
    (hf : f ∈ q.cell.decomposition.level (2*d.properHeight a)) :
    (∀ v, (fun u => q.middle a f u⁻¹ v) ∈ G.Induced d.weights a) ∧
    (∀ u, (fun v => q.middle a f u v⁻¹) ∈ G.Induced d.weights (-d.w₀ a)) := by
  simp only [middle_matrix,inv_inv]
  rw [← q.middle_height] at hf
  exact ⟨fun v => q.cell.left_induced _ (a,-d.w₀ a) _ hf v⁻¹,
    fun u => q.cell.right_induced _ (a,-d.w₀ a) _ hf u⁻¹⟩

theorem middle_ext {f : A} {z : G.Point K → G.Point K → K}
    (hf : f ∈ q.cell.decomposition.level (2*d.properHeight a))
    (hl : ∀ v, (fun u => z u⁻¹ v) ∈ G.Induced d.weights a)
    (hr : ∀ u, (fun v => z u v⁻¹) ∈ G.Induced d.weights (-d.w₀ a))
    (he : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = z u v) :
    ∀ u v, q.middle a f u v = z u v := by
  have hm := q.middle_induced hf
  have h₁ (u : G.Point K) (v : G.Point K) (hv : v ∈ F.U) : q.middle a f u v = z u v := by
    have hh := congrFun (q.on_upper (hm.1 v) (hl v) (fun g hg => by
      simp only [inv_inv,he g hg v hv])) u⁻¹
    simpa only [inv_inv] using hh
  intro u v
  have hh := congrFun (q.on_upper (hm.2 u) (hr u) (fun g hg => by
    simp only [inv_inv,h₁ u g hg])) v⁻¹
  simpa only [inv_inv] using hh

theorem middle_ext_zero {f : A} (hf : f ∈ q.cell.decomposition.level (2*d.properHeight a))
    (he : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = 0) :
    q.cell.decomposition.matrix q.cell.test (a,-d.w₀ a) f = 0 := by
  have h := q.middle_ext (z := fun _ _ => 0) hf
    (fun _ => Submodule.zero_mem _) (fun _ => Submodule.zero_mem _) he
  funext z
  have ht := h z.1⁻¹ z.2⁻¹
  rw [middle_matrix,inv_inv,inv_inv,Prod.mk.eta] at ht
  exact ht

theorem middle_level {m : ℤ} {f : A}
    (hm : ∀ u ∈ F.U, ∀ v ∈ F.U, ∀ a, m < d.properHeight a → q.middle a f u v = 0) :
    f ∈ q.cell.decomposition.level (2*m) := by
  obtain ⟨n,hn⟩ := (q.cell.tower q.covers).exhaust f
  change f ∈ (q.cell.stages n).space at hn
  induction n with
  | zero =>
    rw [q.cell.empty q.covers,Submodule.mem_bot] at hn
    exact hn.symm ▸ Submodule.zero_mem _
  | succ n ih =>
    have he : f ∈ q.cell.decomposition.level (2*(n:ℤ)) := by rw [← heightCut_succ]; exact hn
    by_cases h : (n:ℤ) ≤ m
    · exact q.cell.decomposition.level_mono (by omega : 2*(n:ℤ) ≤ 2*m) he
    apply ih
    have hp := (q.cell.peaks q.covers).rows_zero_iff (n := n) (x := f)
      ⟨Submodule.mem_top,hn⟩
    apply (show f ∈ q.cell.decomposition.layer ⊤ n → f ∈ (q.cell.stages n).space from
      fun h => h.2)
    apply hp.mp
    intro i
    let a := (q.labels.wt n i).1
    have hs := q.expansion.labels_spec q.representative q.opposes q.cell n i
    have hi : d.properHeight a = (n:ℤ) := (d.mem_ordinaryRow.mp hs.1).2
    have hw : q.labels.wt n i = (a,-d.w₀ a) := Prod.ext rfl hs.2
    rw [hw]
    exact q.middle_ext_zero (by rw [hi]; exact he) fun u hu v hv => hm u hu v hv a (by omega)

variable {q} {f : A}

theorem Lead.level (h : q.Lead a f x y) : f ∈ q.cell.decomposition.level (2*d.properHeight a) :=
  q.middle_level fun u hu v hv b hb =>
    h.off u hu v hv b hb.le (fun e => hb.ne (congrArg d.properHeight e.symm))

theorem Lead.full (h : q.Lead a f x y) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (u v : G.Point K) :
    q.middle a f u v = G.regular x u⁻¹ * G.regular y v⁻¹ := by
  refine q.middle_ext (z := fun r s => G.regular x r⁻¹ * G.regular y s⁻¹)
    h.level (fun s => ?_) (fun r => ?_) h.top _ _
  · simp only [inv_inv]
    have he : (fun r => G.regular x r * G.regular y s⁻¹) = G.regular y s⁻¹ • G.regular x :=
      funext fun _ => mul_comm _ _
    rw [he]
    exact Submodule.smul_mem _ _ (d.mem_inducedSpace.mp hx)
  simp only [inv_inv]
  exact Submodule.smul_mem _ (G.regular x r⁻¹) (d.mem_inducedSpace.mp hy)

theorem Lead.outside (h : q.Lead a f x y) (hb : d.properHeight a ≤ d.properHeight b)
    (hn : b ≠ a) (u v : G.Point K) : q.middle b f u v = 0 := by
  have hf := q.cell.decomposition.level_mono (show 2*d.properHeight a ≤ 2*d.properHeight b
    by omega) h.level
  rw [middle_matrix,q.middle_ext_zero hf (fun g hg k hk => h.off g hg k hk _ hb hn)]
  rfl

theorem Lifts.move (h : q.Lifts a x y) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (g k : G.Point K) :
    q.Lifts a (G.regularL g x) (G.regularL k y) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨G.regularL g (G.regularR k f),fun u _ v _ => ?_,fun u _ v _ b hb hn => ?_⟩
  · rw [middle_left,middle_right,hf.full hx hy,mul_inv_rev,mul_inv_rev,regular_left,regular_left]
  rw [middle_left,middle_right,hf.outside hb hn]

end
end CharTwo.AffineGroup.Flag.Data.SectionData
