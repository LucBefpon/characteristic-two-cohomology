import PhaseTwo.RepAxisWeight

/-!
# A good face submodule detects the moving unipotent directions

The only extra assumption on the submodule is that it contains the squares
of the highest vectors. This holds for every intermediate ring.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceLine_square (i : face d J) : faceLine u (i+i) = faceLine u i ^ 2 := by
  unfold faceLine
  rw [sq,← Subalgebra.coe_mul,← map_mul,AddMonoidAlgebra.single_mul_single,one_mul]

variable {u e} {P : Submodule K B} (hp : Weights.Stable X.rep.onPoints P)
    (hf : FullSlots u e P) (hs : ∀ z : B, z ^ 2 ∈ P)
    (z : B →ₐ[K] K) (hz : ∀ i : face d J, z (faceLine u i) ≠ 0)

include hp hf hs hz in
theorem separates_axis (red : G.Reductive) (hj : OppositionStable d J)
    {a : F.P} (ha : a ∈ outRoots d J) (v : G.lie) (hv : F.T.Weight a v) (hn : v ≠ 0) :
    ∃ y ∈ P, X.orbitDifferential z v y ≠ 0 ∧
      ∀ b : F.P, d.height a ≤ d.height b → b ≠ a →
        ∀ w : G.lie, F.T.Weight b w → X.orbitDifferential z w y = 0 := by
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have h : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  obtain ⟨i,f,hf'⟩ := axis_section red p h hr rank.central hj ⟨a,ha⟩
  let j := i+i
  have hjP : faceLine u j ∈ P := (faceLine_square u i).symm ▸ hs (faceLine u i)
  obtain ⟨x,hx,hxi,hxj⟩ := hf j hjP f
  have hstage : x.val ∈ e.stage (d.height j.val) {j} := by
    refine ⟨x.property,fun k hk => ?_⟩
    exact hxj k (fun he => hk (Finset.mem_singleton.mpr he))
  let t := (p.parameters.root a (Finset.mem_sdiff.mp ha).1).plus
  obtain ⟨y,hy,hy',hw,hyv⟩ := active_weight e p.separates t hp x hx hstage
    (fun s => by rw [hxi]; exact hf' s)
  have hyv' : X.rep.action v.val y ≠ 0 := by
    obtain ⟨c,hc⟩ := h.plus _ (Finset.mem_sdiff.mp ha).1 v hv
    have hcn : c ≠ 0 := fun h0 => hn (hc.trans (by rw [h0,zero_smul]))
    rw [hc,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero hcn hyv
  let q := d.orderSectionData red
  refine ⟨y,hy,?_,fun b hb hba w hw' => ?_⟩
  · obtain ⟨_,hh⟩ := raised_top e p.separates q hv hy' hw le_rfl hyv'
    obtain ⟨c,hc⟩ := faceLine_span u hh
    have hcn : c ≠ 0 := fun h0 => hyv' (hc.trans (by rw [h0,zero_smul]))
    rw [AlgebraAction.orbitDifferential_apply,hc,map_smul]
    exact smul_ne_zero hcn (hz _)
  have h0 : X.rep.action w.val y = 0 := by
    by_contra hn'
    exact hba (raised_top e p.separates q hw' hy' hw hb hn').1
  rw [AlgebraAction.orbitDifferential_apply,h0,map_zero]

include hp hf hs hz in
theorem detects_unipotent (red : G.Reductive) (hj : OppositionStable d J)
    {v : G.lie} (hv : ∀ a : F.P, d.weightProj a v ≠ 0 → a ∈ outRoots d J)
    (hk : ∀ y ∈ P, X.orbitDifferential z v y = 0) : v = 0 := by
  by_contra hn
  let S := (d.adSplit.support v).filter fun a => d.weightProj a v ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    apply hn
    rw [← d.adSplit.sum_proj v]
    exact Finset.sum_eq_zero fun a ha => by
      by_contra hne
      exact h ⟨a,Finset.mem_filter.mpr ⟨ha,hne⟩⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image d.height hS
  obtain ⟨ha',hne⟩ := Finset.mem_filter.mp ha
  obtain ⟨y,hy,hyv,hyw⟩ := separates_axis hp hf hs z hz red hj (hv a hne)
    _ (d.weightProj_weight a v) hne
  have he := hk y hy
  rw [← d.adSplit.sum_proj v,map_sum,LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem a ha'] at he
  · exact hyv he
  intro b hb hba
  by_cases h : d.weightProj b v = 0
  · change X.orbitDifferential z (d.weightProj b v) y = _
    rw [h,map_zero,LinearMap.zero_apply]
  exact hyw b (hmin b (Finset.mem_filter.mpr ⟨hb,h⟩)) hba _ (d.weightProj_weight b v)


end PhaseTwo.Rep
