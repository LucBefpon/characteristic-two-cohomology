import PhaseTwo.RepProductSupport
import CharTwo.SymbolBorelDensity
import CharTwo.SymbolParametricSpace

/-!
# Ordered triples of subgroups meeting every positive root
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup CharTwo.Local
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open scoped Pointwise
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (H₁ H₂ H₃ : Subgroup (G.Point K))

def threeFamily (F : G.Flag) (H₁ H₂ H₃ : Subgroup (G.Point K)) : Set (G.Point K) :=
  (↑(F.plus ⊓ H₁) : Set (G.Point K)) * ↑(F.plus ⊓ H₂) * ↑(F.plus ⊓ H₃)

def familyDirections (B : Subgroup (G.Point K)) : AddSubmonoid G.lie :=
  curveDirections B B.one_mem (fun _ hu _ hv => B.mul_mem hu hv)

include h ht in
theorem three_directions (h₂ : F.T.τ.range ≤ H₂)
    (hr : ∀ b, ∀ hb : b ∈ d.roots,
      (∀ t, (p.root b hb).plus.u t ∈ H₁) ∨ (∀ t, (p.root b hb).plus.u t ∈ H₂) ∨
        (∀ t, (p.root b hb).plus.u t ∈ H₃)) :
    SubgroupDirections F.plus (threeFamily F H₁ H₂ H₃) := by
  constructor
  · rintro _ ⟨_,⟨_,hi,_,hj,rfl⟩,_,hk,rfl⟩
    exact F.plus.mul_mem (F.plus.mul_mem hi.1 hj.1) hk.1
  let U := familyDirections (F.plus ⊓ H₁)
  let V := familyDirections (F.plus ⊓ H₂)
  let W := familyDirections (F.plus ⊓ H₃)
  intro v hv
  suffices hv' : v ∈ U ⊔ V ⊔ W by
    obtain ⟨u,hu,w,hw,rfl⟩ := AddSubmonoid.mem_sup.mp hv'
    obtain ⟨i,hi,j,hj,rfl⟩ := AddSubmonoid.mem_sup.mp hu
    exact Along.mul (Along.mul hi hj) hw
  obtain ⟨s,y,hy,he⟩ := F.T.ad_expansion_subgroup F.torus_plus hv
  rw [← he]
  apply AddSubmonoid.sum_mem
  intro i hi
  obtain ⟨h₀,h₁,hᵥ⟩ := hy i hi
  by_cases hn : i = 0
  · subst i
    apply AddSubmonoid.mem_sup_left
    apply AddSubmonoid.mem_sup_right
    exact ⟨_,F.T.line_velocity (ht _ h₀),fun _ => ⟨F.torus_plus ⟨_,rfl⟩,h₂ ⟨_,rfl⟩⟩⟩
  have ha : i ∈ d.roots := (d.positive _).mpr ⟨hn,y i,hᵥ,h₁,h₀⟩
  obtain ⟨c,hc⟩ := h.plus i ha (y i) h₀
  rw [hc]
  have incl (H : Subgroup (G.Point K)) (h' : ∀ t, (p.root i ha).plus.u t ∈ H) :
      c • (p.root i ha).plus.vector ∈ familyDirections (F.plus ⊓ H) :=
    ⟨_,HasVelocity.parameter (p.root i ha).plus c,
      fun _ => ⟨((p.root i ha).positive _).1,h' _⟩⟩
  rcases hr i ha with h'|h'|h'
  · exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left (incl _ h'))
  · exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (incl _ h'))
  exact AddSubmonoid.mem_sup_right (incl _ h')


variable {Q : AffineGroup K B} {V : Q.Flag}

include h ht in
theorem three_dense (α : G.Hom Q) (he : V.plus = F.plus.map α.point)
    (h₂ : F.T.τ.range ≤ H₂)
    (hr : ∀ b, ∀ hb : b ∈ d.roots,
      (∀ t, (p.root b hb).plus.u t ∈ H₁) ∨ (∀ t, (p.root b hb).plus.u t ∈ H₂) ∨
        (∀ t, (p.root b hb).plus.u t ∈ H₃)) :
    UpperDense V (α.point '' (threeFamily F H₁ H₂ H₃)) := by
  intro a ha g hg
  rw [he] at hg
  obtain ⟨x,hx,rfl⟩ := hg
  change x.eval (α.pull a) = 0
  apply (three_directions h ht H₁ H₂ H₃ h₂ hr).dense _ F.positive.1.2.1 _ hx
  exact fun y hy => ha _ ⟨y,hy,rfl⟩

end PhaseTwo.Rep
