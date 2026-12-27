import PhaseTwo.RepRootEnds

/-!
# The linear representatives for the residual restricted law
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root

variable (e : RootEnds g h)


abbrev RootSource := rootVariable (αr) × e.params

def rootRep : RootSource g h e →ₗ[K] G.lie :=
  ((Sh).comp (rootVariable (αr)).subtype).coprod
    (((LinearMap.toSpanSingleton K G.lie Fₐ).comp e.bot) +
      ((LinearMap.toSpanSingleton K G.lie Eₐ).comp e.top))

theorem rootRep_apply (w : RootSource g h e) :
    rootRep g h e w = Sh w.1.val + (e.bot w.2 • Fₐ + e.top w.2 • Eₐ) := rfl

theorem rootRep_ker (w : RootSource g h e) : G.model.ad Fₐ (rootRep g h e w) = 0 := by
  have hx : G.model.ad Fₐ (Sh w.1.val) = 0 := g.shifted_flat h w.1.property.1
  have hf : G.model.ad Fₐ Fₐ = 0 := p.vector_kernel g.root
  have he : G.model.ad Fₐ Eₐ = Hₐ := by rw [p.vectors_eq g.root,Root.coroot_bracket _ g.root]
  rw [rootRep_apply,map_add,map_add,map_smul,map_smul,hx,hf,he,e.kills,smul_zero,
    zero_add,zero_add]

theorem rootRep_disjoint (w : RootSource g h e) (hw : rootRep g h e w ∈ orbitImage Fₐ) :
    w = 0 := by
  obtain ⟨x,t⟩ := w
  have he : e.bot t • Fₐ + e.top t • Eₐ + Sh x.val ∈ (Tₐ).image := by
    rw [add_comm]
    exact hw
  have ht := e.independent t x.val x.property.1 he
  subst t
  rw [map_zero,map_zero,zero_smul,zero_smul,zero_add,zero_add] at he
  have hx := rootVariable_disjoint (αr) x.property (g.shifted_image h x.property.1 he)
  exact Prod.ext (Subtype.ext hx) rfl

theorem rootRep_gen : (G.model.ad Fₐ).ker ≤ orbitImage Fₐ ⊔ (rootRep g h e).range := by
  apply e.span _ le_sup_left
  · intro x hx
    let w : rootVariable (αr) := ⟨_,omitCoroot_mem (αr) hx g⟩
    have hw : Sh (omitCoroot (αr) x) ∈ (rootRep g h e).range := by
      refine ⟨(w,0),?_⟩
      change Sh (omitCoroot (αr) x) + (e.bot 0 • Fₐ + e.top 0 • Eₐ) = _
      rw [map_zero,map_zero,zero_smul,zero_smul,zero_add,add_zero]
    have hm : readCoroot (αr) x • Hₐ ∈ orbitImage Fₐ :=
      Submodule.smul_mem _ _ (p.coroot_in g.root)
    refine Submodule.mem_sup.mpr ⟨_,hm,_,hw,?_⟩
    rw [omitCoroot_apply,map_sub,map_smul,g.shifted_coroot h,add_sub_cancel]
  intro t
  apply Submodule.mem_sup_right
  refine ⟨(0,t),?_⟩
  change Sh 0 + _ = _
  rw [map_zero,zero_add]
  rfl


end PhaseTwo.Rep
