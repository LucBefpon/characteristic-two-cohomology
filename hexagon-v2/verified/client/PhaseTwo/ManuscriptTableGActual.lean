import PhaseTwo.ManuscriptTableGCascade

/-!
# Explicit G₂ representatives

The two reflection lifts use the opposite root parametrizations in
their rank-one subgroups. For the longest element take the product
over the two cascade roots. Their Lie representatives are respectively
the negative root vectors and the sum over the negative cascade.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

open SemisimpleClass (short_root)

theorem cascade_eq (red : G.Reductive) :
    d.cascade = {rt ht 3 2,ht.simple 0} := by
  have h : typeG2.cascade = {![3,2],![1,0]} := by
    have h₁ : ofList 2 [3,2] = ![3,2] := by funext i; fin_cases i <;> decide
    have h₂ : ofList 2 [1,0] = ![1,0] := by funext i; fin_cases i <;> decide
    ext x
    simp only [typeG2,mkCartanSystem,toFinsetOfList,List.mem_toFinset,List.map_cons,
      List.map_nil,cascadeG2L,List.mem_cons,List.not_mem_nil,or_false,h₁,h₂,Finset.mem_insert,
      Finset.mem_singleton]
  rw [ht.cascade_eq red,h,Finset.image_insert,Finset.image_singleton,short,rt_map,rt_map]

def choices (p : d.RootGroups) : d.CascadeParameters := ⟨p.member⟩

theorem longest_sum (red : G.Reductive) {p : d.RootGroups} (h : p.RootSpaces) :
    (choices p).X = rootVec p (-rt ht 3 2) + rootVec p (-ht.simple 0) := by
  have he : (choices p).X = ∑ a ∈ d.cascade, p.vectors a := by
    rw [CascadeParameters.X,← Finset.sum_attach d.cascade p.vectors,Finset.attach_eq_univ]
    exact Finset.sum_congr rfl (fun i _ => (p.vectors_eq (d.recursion.subset i.property)).symm)
  have hn : rt ht 3 2 ≠ ht.simple 0 := by rw [short,ne_eq,rt_eq]; decide
  rw [he,cascade_eq ht red,Finset.sum_insert (by rw [Finset.mem_singleton]; exact hn),
    Finset.sum_singleton,rootVec_neg_pos h.support.signed p (dominant_theta ht red).root,
    rootVec_neg_pos h.support.signed p (ht.simple_mem_roots 0)]

variable {l s : F.P ≃ₗ[ℤ] F.P}

theorem explicit (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i) {p : d.RootGroups} (h : p.RootSpaces) :
    let g := (p.root _ (dominant_theta ht red).root).n
    let m := (p.root _ (short_root ht red)).n
    let n := (choices p).n
    F.Implements g l.toLinearMap ∧ g^2 = 1 ∧
    F.Implements m s.toLinearMap ∧ m^2 = 1 ∧
    F.Implements n d.w₀.toLinearMap ∧ n^2 = 1 ∧
    ∃ x y z : Null G, x.val = rootVec p (-rt ht 3 2) ∧
      y.val = rootVec p (-rt ht 2 1) ∧
      z.val = rootVec p (-rt ht 3 2) + rootVec p (-ht.simple 0) ∧
      IsConj (expPoint red x).val g ∧ IsConj (expPoint red y).val m ∧
      IsConj (expPoint red z).val n := by
  intro g m n
  have hg : F.Implements g l.toLinearMap := by
    rw [show l.toLinearMap = d.rootReflection (rt ht 3 2) from LinearMap.ext hl]
    exact (p.root _ (dominant_theta ht red).root).implements
  have hm : F.Implements m s.toLinearMap := by
    rw [show s.toLinearMap = d.rootReflection (rt ht 2 1) from LinearMap.ext hs]
    exact (p.root _ (short_root ht red)).implements
  have hgi : g^2 = 1 := (invol_iff _).mpr (p.root _ (dominant_theta ht red).root).inv
  have hmi : m^2 = 1 := (invol_iff _).mpr (p.root _ (short_root ht red)).inv
  obtain ⟨a,ha,_,e⟩ := long_row.{0} ht red sc
  obtain ⟨b,hb,_,f⟩ := short_row.{0} ht red sc
  have he : a = l := LinearEquiv.ext fun i => (ha i).trans (hl i).symm
  have hf : b = s := LinearEquiv.ext fun i => (hb i).trans (hs i).symm
  subst a b
  obtain ⟨x,hx,hx'⟩ := root_match red h hg hgi e.rankInt (long_negated ht red sc hl)
  obtain ⟨y,hy,hy'⟩ := root_match red h hm hmi f.rankInt (short_negated ht red sc hs)
  obtain ⟨hi,hz,_⟩ := (choices p).manuscript red
  exact ⟨hg,hgi,hm,hmi,cascade_implements red (choices p),hi,x,y,⟨_,hz⟩,hx,hy,
    longest_sum ht red h,hx',hy',(exp_cascade_conjugate red (choices p) hz).symm⟩

end PhaseTwo.ManuscriptTable.GTwo
