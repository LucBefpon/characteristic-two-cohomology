import CharTwo.HeightTransfer

/-!
# Cohomological components in the inverse scalar twist

The cochain length projections commute with the group action and with
all torus projections. In particular they preserve the intrinsic height
bounds, even for a nonsplit filtration.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A)

/-- The projection to cohomological degree q with the twisted scalar structure. -/
def cupPart (q : ℕ) : Untwist K G.H →ₗ[K] Untwist K G.H where
  toFun x := Untwist.of K G.H (Bar.component K G.Aug q (Untwist.val x))
  map_add' x y := by
    change Untwist.of K G.H (Bar.component K G.Aug q (Untwist.val x + Untwist.val y)) = _
    rw [map_add,map_add]
  map_smul' k x := by
    rw [Untwist.val_smul, map_smul, RingHom.id_apply, Untwist.smul_of]

theorem cupPart_mem (q : ℕ) (x : Untwist K G.H) : G.cupPart q x ∈ Untwist.sub (G.Hq q) :=
  Bar.component_mem _ _ _ _

theorem cupPart_same {q : ℕ} {x : Untwist K G.H} (hx : x ∈ Untwist.sub (G.Hq q)) :
    G.cupPart q x = x := congrArg (Untwist.of K G.H) (Bar.component_same (Untwist.mem_sub.mp hx))

theorem cupPart_other {q j : ℕ} {x : Untwist K G.H} (hx : x ∈ Untwist.sub (G.Hq j))
    (h : q ≠ j) : G.cupPart q x = 0 :=
  (congrArg (Untwist.of K G.H) (Bar.component_other (Untwist.mem_sub.mp hx) h)).trans (map_zero _)

theorem sum_cupPart (x : Untwist K G.H) : ∃ N : ℕ, ∑ i ∈ Finset.range N, G.cupPart i x = x := by
  obtain ⟨n,hn⟩ := Bar.sum_components (Untwist.val x)
  have he := congrArg (Untwist.of K G.H).toAddEquiv.toAddMonoidHom hn
  rw [map_sum] at he
  exact ⟨n,he⟩

variable [IsAlgClosed K] (s : G.Smooth)

theorem cupPart_stable (g : G.Point K) {q : ℕ} {x : Untwist K G.H}
    (hx : x ∈ Untwist.sub (G.Hq q)) :
    (G.cupUntwist s).act g x ∈ Untwist.sub (G.Hq q) := by
  unfold cupUntwist
  rw [AlgebraAction.untwist_act, G.cup_act]
  exact actH_graded g (Untwist.mem_sub.mp hx)

theorem cupPart_act (g : G.Point K) (q : ℕ) (x : Untwist K G.H) :
    G.cupPart q ((G.cupUntwist s).act g x) = (G.cupUntwist s).act g (G.cupPart q x) := by
  obtain ⟨n,hn⟩ := G.sum_cupPart x
  rw [← hn,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := G.cupPart_mem j x
  have hg := G.cupPart_stable s g hj
  by_cases h : q = j
  · subst j
    rw [G.cupPart_same hg, G.cupPart_same hj]
  rw [G.cupPart_other hg h, G.cupPart_other hj h, map_zero]

namespace Flag.Data
variable {G} {F : G.Flag} (d : F.Data)

theorem cupPart_W {m : ℤ} {x : Untwist K G.H} (hx : x ∈ d.W (G.cupUntwist s).rep m)
    (q : ℕ) : G.cupPart q x ∈ d.W (G.cupUntwist s).rep m := by
  apply (d.split _).level_map (d.split _) (G.cupPart q) _ hx
  intro g y
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,G.cupPart_act]

theorem cupPart_proj (x : Untwist K G.H) (q : ℕ) (i : F.P) :
    G.cupPart q ((d.split (G.cupUntwist s).rep).proj i x) =
      (d.split (G.cupUntwist s).rep).proj i (G.cupPart q x) := by
  apply (d.split _).natural (d.split _) (G.cupPart q) _ i x
  intro g _ y
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,G.cupPart_act]

theorem proj_cupDegree {q : ℕ} {x : Untwist K G.H} (hx : x ∈ Untwist.sub (G.Hq q)) (i : F.P) :
    (d.split (G.cupUntwist s).rep).proj i x ∈ Untwist.sub (G.Hq q) := by
  have hm := G.cupPart_mem q ((d.split (G.cupUntwist s).rep).proj i x)
  rwa [d.cupPart_proj, G.cupPart_same hx] at hm

end Flag.Data
end
end CharTwo.AffineGroup
