import PhaseTwo.RepRootRetract

/-!
# The transverse restricted law has the reduced nullcone of the torus quotient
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

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    (hs : Function.Surjective π)
    (hp : ∀ b, π b = 0 ↔ Lattice.pair b (d.coroot a) = 0)
local notation "Sₐ" => subtorus F.T hs
local notation "Jₐ" => Torus.central (subtorus F.T hs) ⊤

open _root_.PhaseTwo.Residual
variable {Q : AffineGroup K B} (P : LieProjection (subtorus F.T hs) Q)


include g h hp

theorem projection_kernel (hu : u ∈ d.flatSpace a) :
    P.map u = 0 ↔ u ∈ K ∙ Hₐ := by
  rw [P.ker _ (flat_subcentral h hs hp hu)]
  refine ⟨fun hz => subtorus_inter g h hs hp hz hu,?_⟩
  exact fun hz => (Submodule.span_singleton_le_iff_mem _ _).mpr
    (subtorus_coroot hs hp (αr)) hz

theorem projection_injective :
    Function.Injective (P.map.comp (rootVariable (αr)).subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  exact Subtype.ext (rootVariable_disjoint (αr) w.property
    ((projection_kernel g h hs hp P w.property.1).mp hw))

include ht red in
theorem projection_square (w : rootVariable (αr)) :
    rootResidualSq g h ht red w = 0 ↔ Q.rsq (P.map w.val) = 0 := by
  rw [P.sq _ (flat_subcentral h hs hp w.property.1),
    projection_kernel g h hs hp P (flat_square_closed g h ht red w.property.1),
    ← omitCoroot_zero]
  exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩

include ht in
theorem projection_onto (v : Q.lie) (hv : Q.rsq v = 0) :
    ∃ x : rootVariable (αr), P.map x.val = v := by
  obtain ⟨x,hx,hz,he⟩ := P.onto _ hv
  have hm := subcentral_null_flat g h ht hs hp hx hz
  have hh : P.map Hₐ = 0 := (projection_kernel g h hs hp P (g.coroot_flat (αr))).mpr
    (Submodule.mem_span_singleton_self _)
  refine ⟨⟨_,omitCoroot_mem (αr) hm g⟩,?_⟩
  change P.map (omitCoroot (αr) x) = _
  rw [omitCoroot_apply,map_sub,map_smul,hh,smul_zero,sub_zero,he]

def rootBase : LieBase (rootSlice g h ht red e) Q e.params where
  incl := (P.map.comp (rootVariable (αr)).subtype).prodMap LinearMap.id
  inj := by
    intro w t he
    exact Prod.ext ((projection_injective g h hs hp P) (congrArg Prod.fst he))
      (congrArg (fun x : Q.lie × e.params => x.2) he)
  sq w := by
    change (rootResidualSq g h ht red w.1,(0 : e.params)) = 0 ↔ Q.rsq (P.map w.1.val) = 0
    rw [← projection_square g h ht red hs hp P]
    exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h rfl⟩
  onto := by
    rintro ⟨v,t⟩ hv
    obtain ⟨w,hw⟩ := projection_onto g h ht hs hp P v hv
    exact ⟨(w,t),Prod.ext hw rfl⟩


end PhaseTwo.Rep
