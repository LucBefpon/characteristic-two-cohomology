import PhaseTwo.ManuscriptEmbeddingEven
import PhaseTwo.ManuscriptEmbeddingField

/-!
# Borel extraction in fractional modules
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {v z : R}

theorem Frame.borel_trace (f : Frame p X j C v z) (red : G.Reductive)
    (M : Submodule K R) {a : R} (ha : borel p (j a) ∈ M.map j.toLinearMap) :
    v * (C a)^2 ∈ M := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red _ d
  let q := rank.sectionData hd red
  have hs := f.roots
  have ht := f.chart.decompose red hs hd rank q.expansion q.representative.involutive
    (hs.longest rank.central) f.dual f.invariant f.unit a
  obtain ⟨c,hc,he⟩ := f.trace
  obtain ⟨b,hb,hb'⟩ := ha
  change j b = _ at hb'
  have he' : b = c • (v * (C a)^2) := by
    apply f.chart.inj
    rw [hb',ht,he,map_smul,map_mul,map_pow,smul_mul_assoc]
  rw [he'] at hb
  simpa only [inv_smul_smul₀ hc] using M.smul_mem c⁻¹ hb

theorem Frame.lie (f : Frame p X j C v z) (red : G.Reductive)
    (M : Submodule K R) (h : ∀ w : G.lie, ∀ x ∈ M, X.rep.action w.val x ∈ M) {a : R}
    (ha : a ∈ M) : v * (C a)^2 ∈ M := by
  have sep := G.separating_of_smooth red.smooth
  refine f.borel_trace red M (extraction p sep _ ?_ (Submodule.mem_map_of_mem ha))
  rintro w _ ⟨b,hb,rfl⟩
  exact ⟨_,h w b hb,f.chart.deriv sep w b⟩

variable [IsDomain R] [Algebra R E] [IsFractionRing R E] [IsScalarTower K R E]
    [CharP R 2] {D : E →+ E}

theorem Frame.fraction (f : Frame p X j C v z) (red : G.Reductive) (hd : Extension C D)
    (M : Submodule K E) (h : ∀ w : G.lie, ∀ x ∈ M, diff X E w x ∈ M) {x : E}
    (hx : x ∈ M) : algebraMap R E v * (D x)^2 ∈ M := by
  obtain ⟨a,b,hb,hx'⟩ := Jacobson.clear_square R x
  let L : Submodule K R := {
    carrier := {y | algebraMap R E y / algebraMap R E (b^2) ∈ M}
    zero_mem' := by simp
    add_mem' := by
      intro y u hy hu
      change algebraMap R E (y+u) / _ ∈ M
      rw [map_add,add_div]
      exact M.add_mem hy hu
    smul_mem' := by
      intro c y hy
      change algebraMap R E (c • y) / _ ∈ M
      rw [show algebraMap R E (c • y) = c • algebraMap R E y from
        map_smul (IsScalarTower.toAlgHom K R E) c y,smul_div_assoc]
      exact M.smul_mem c hy }
  have h₀ := Jacobson.denominator_ne_zero E hb
  have ha : a ∈ L := by
    change algebraMap R E a / algebraMap R E (b^2) ∈ M
    rwa [←hx',mul_div_cancel_right₀ _ h₀]
  have hL (w : G.lie) (y : R) (hy : y ∈ L) : X.rep.action w.val y ∈ L := by
    change algebraMap R E _ / algebraMap R E (b^2) ∈ M
    rw [← (diff_clear (X := X) w (a := y) (b := b) (div_mul_cancel₀ _ h₀)),mul_div_cancel_right₀ _ h₀]
    exact h w _ hy
  have hm := f.lie red L hL ha
  change algebraMap R E (v*(C a)^2) / algebraMap R E (b^2) ∈ M at hm
  rw [map_mul,map_pow,←hd.clear hx',mul_pow,←map_pow,mul_left_comm,mul_div_cancel_left₀ _ h₀] at hm
  exact hm

theorem Frame.translates (f : Frame p X j C v z) (red : G.Reductive) (hd : Extension C D)
    (M : Submodule K E) (h : ∀ w : G.lie, ∀ x ∈ M, diff X E w x ∈ M)
    (hg : ∀ g, ∀ x ∈ M, translate X E g x ∈ M)
    {x : E} (hx : x ∈ M) (g : G.Point K) :
    (D x)^2 * algebraMap R E (X.act g v) ∈ M := by
  have hh := hg g _ (f.fraction red hd M h (hg g⁻¹ _ hx))
  have he : translate X E g (translate X E g⁻¹ x) = x := by
    obtain ⟨a,b,hb,hx'⟩ := Jacobson.clear_square R x
    apply mul_right_cancel₀ (Jacobson.denominator_ne_zero E hb)
    have h' := congrArg (translate X E g) (congrArg (translate X E g⁻¹) hx')
    rw [map_mul,translate_base,translate_base,map_mul,translate_base,translate_base,
      Canonical.act_inv_apply,Canonical.act_inv_apply] at h'
    exact h'.trans hx'.symm
  rwa [map_mul,translate_base,map_pow,hd.commutes g (f.invariant g),he,mul_comm] at hh

end
end PhaseTwo.ManuscriptEmbedding
