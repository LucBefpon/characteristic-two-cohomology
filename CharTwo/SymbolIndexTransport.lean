import CharTwo.SymbolIndexCharts

/-!
# The indexing and gradings do not depend on the torus coordinates

For the same embedded maximal torus and positive Borel, the unique
change of chart transports the cascade, longest element, self-dual
dominant monoid, both gradings and the induced modules.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F E : G.Flag}

namespace ChartChange
variable (c : F.ChartChange E) {S C : Finset F.P} {a : F.P}

theorem highest (h : Highest S a) : Highest (S.image c.e) (c.e a) := by
  refine ⟨Finset.mem_image_of_mem _ h.1,fun b hb hba => ?_⟩
  obtain ⟨b,hbs,rfl⟩ := Finset.mem_image.mp hb
  apply congrArg c.e
  apply h.2 b hbs
  have aux {z : E.P} (hz : z ∈ AddSubmonoid.closure (S.image c.e : Set E.P)) :
      c.e.symm z ∈ AddSubmonoid.closure (S : Set F.P) := by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      rw [c.e.symm_apply_apply]
      exact AddSubmonoid.subset_closure hx
    | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact AddSubmonoid.add_mem _ hx hy
  simpa only [map_sub,c.e.symm_apply_apply] using aux hba

variable (d : F.Data) (j : E.Data)

section
variable [Infinite K]

theorem recursion (h : Cascade d.coroot S C) (hs : S ⊆ d.roots) :
    Cascade j.coroot (S.image c.e) (C.image c.e) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact .empty
  | @step S C a ha _ ih =>
    rw [Finset.image_insert]
    refine Cascade.step (c.highest ha) ?_
    rw [Finset.filter_image]
    simp only [c.pairing d j (hs ha.1)]
    exact ih ((Finset.filter_subset _ _).trans hs)

theorem weight {V : Type} [AddCommGroup V] [Module K V] (ρ : G.Representation V) (i : F.P) :
    d.weight ρ i = j.weight ρ (c.e i) := by
  apply Submodule.ext
  intro x
  change (∀ g ∈ F.T.τ.range, ρ.onPoints g x = F.T.χ i g • x) ↔
    (∀ g ∈ E.T.τ.range, ρ.onPoints g x = E.T.χ (c.e i) g • x)
  simp only [c.torus,c.character_eq]

include c in
theorem W {V : Type} [AddCommGroup V] [Module K V] (ρ : G.Representation V) :
    d.W ρ = j.W ρ := by
  funext m
  apply le_antisymm
  · apply j.W_maximal ρ ((d.split ρ).level_stable _)
    intro i x hx hw hn
    obtain ⟨i,rfl⟩ := c.e.surjective i
    rw [c.height d j]
    rw [← c.weight d j ρ] at hw
    exact d.W_weight ρ hx hw hn
  · apply d.W_maximal ρ ((j.split ρ).level_stable _)
    intro i x hx hw hn
    rw [← c.height d j i]
    rw [c.weight d j ρ] at hw
    exact j.W_weight ρ hx hw hn

theorem nabla (i : F.P) : d.nabla i = j.nabla (c.e i) := by
  apply Submodule.ext
  intro x
  change (_ ∧ (∀ g, ∀ u ∈ unipotents F.minus, x (g*u⁻¹) = x g) ∧
    ∀ g, ∀ t ∈ F.T.τ.range, x (g*t⁻¹) = F.T.χ i t * x g) ↔
    (_ ∧ (∀ g, ∀ u ∈ unipotents E.minus, x (g*u⁻¹) = x g) ∧
    ∀ g, ∀ t ∈ E.T.τ.range, x (g*t⁻¹) = E.T.χ (c.e i) t * x g)
  simp only [c.negative,c.torus,c.character_eq]

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem cascade : d.cascade.image c.e = j.cascade := by
  have hc := c.recursion d j d.recursion (Finset.Subset.refl _)
  rw [c.roots d j] at hc
  have h := (j.index_geometry red).1
  exact (j.kostant_iff red _).mp ((h.subsystem.cascade_iff h.positive).mp hc)

theorem degree (i : F.P) : j.degree (c.e i) = d.degree i := by
  rw [Data.degree_sum,Data.degree_sum,← c.cascade d j red,Finset.sum_image c.e.injective.injOn]
  exact Finset.sum_congr rfl fun _ ha => c.pairing d j (d.recursion.subset ha) i

theorem η : j.η = dualMap c.e.symm.toLinearMap d.η := by
  have hh (x : E.P) : Lattice.pair x j.η = Lattice.pair x (dualMap c.e.symm.toLinearMap d.η) := by
    obtain ⟨u,rfl⟩ := c.e.surjective x
    rw [c.transposes]
    exact c.degree d j red u
  have hv (v : E.Y) (i : Fin E.rank) : Lattice.pair (unitVector i) v = v i := by
    rw [← pair_unit v i]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact funext fun i => (hv _ i).symm.trans ((hh _).trans (hv _ i))

theorem longest (i : F.P) : j.w₀ (c.e i) = c.e (d.w₀ i) := by
  apply (show c.e i - j.w₀ (c.e i) = c.e i - c.e (d.w₀ i) → _ from sub_right_inj.mp)
  rw [(j.index_geometry red).2,← map_sub,(d.index_geometry red).2,← c.cascade d j red,
    Finset.sum_image c.e.injective.injOn,map_sum]
  exact Finset.sum_congr rfl fun _ ha => by rw [c.pairing d j (d.recursion.subset ha),map_smul]

theorem gamma (i : F.P) : c.e i ∈ j.Γ ↔ i ∈ d.Γ := by
  rw [Data.mem_Γ,Data.mem_Γ,c.longest d j red,← map_neg,c.e.injective.eq_iff]

theorem lambda (i : F.P) : c.e i ∈ j.Λ ↔ i ∈ d.Λ := by
  change (_ ∈ j.Γ ∧ j.Dominant _) ↔ (_ ∈ d.Γ ∧ d.Dominant _)
  rw [c.gamma d j red,c.dominant d j]

include c in
theorem r : d.r = j.r := by
  have hn {H : G.Flag} (x : H.Data) : x.cascade.card = x.r := by
    have he := (x.index_geometry red).2
    apply he.rank
    intro a
    change x.w₀.toLinearMap (x.w₀.toLinearMap a) = a
    rw [← x.expansion_iff.mp he,x.cascade_involution]
  rw [← hn d,← hn j,← c.cascade d j red,Finset.card_image_of_injective _ c.e.injective]

include c in
theorem D : d.D = j.D := by
  rw [Data.D,Data.D,c.N d j,c.r d j red]

end ChartChange
end
end CharTwo.AffineGroup.Flag
