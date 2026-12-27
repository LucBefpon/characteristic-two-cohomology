import PhaseTwo.ManuscriptPicardBruhatRegular

/-!
# Laurent dependence on the simple-root scalings

An arbitrary signed root is a character of the adjoint torus. This
makes its value regular in the simple scalings even when lifting to
the original torus is inseparable.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

theorem complete (hc : Function.Bijective (restriction d)) (D : System d)
    (ha : a ∈ simpleRoots d.roots) : ∃ i, a = D.α i := by
  by_contra! hn
  let j : Node d := ⟨a,ha⟩
  obtain ⟨b,hb⟩ := hc.2 (Pi.single j 1)
  have hz (i : Fin F.rank) : Lattice.pair b (d.coroot (D.α i)) = 0 := by
    let k : Node d := ⟨D.α i,D.simple i⟩
    have h : k ≠ j := fun e => hn i (congrArg Subtype.val e.symm)
    change restriction d b k = 0
    rw [hb,Pi.single_eq_of_ne h]
  have he := D.basis b
  simp only [hz,zero_smul,Finset.sum_const_zero] at he
  have h := congrFun hb j
  rw [←he,map_zero,Pi.zero_apply,Pi.single_eq_same] at h
  exact zero_ne_one h

abbrev Source (_D : System d) := SplitMap.Laurent K F.rank

def entries (D : System d) (t : TorusPoints K F.rank) : TorusPoints K F.rank :=
  fun i => (character (D.α i) t)⁻¹

theorem entry_one (D : System d) : entries D 1 = 1 :=
  funext fun _ => by rw [entries,character_one,inv_one];rfl

theorem all_entries [IsAlgClosed K] (D : System d) (s : TorusPoints K F.rank) :
    ∃ t, entries D t = s := by
  obtain ⟨L,hL⟩ := prescribed (ABComplement.units_injective K) D (fun i => Additive.ofMul (s i)⁻¹)
  obtain ⟨b,rfl⟩ := ABComplement.evaluates_onto L
  refine ⟨b,funext fun i => ?_⟩
  have he : character (D.α i) b = (s i)⁻¹ := congrArg Additive.toMul (hL i)
  rw [entries,he,inv_inv]

def effective (D : System d) : AddSubgroup F.P where
  carrier := {a | ∃ v : (Source D)ˣ, ∀ t : TorusPoints K F.rank,
    Units.map (SplitMap.eval K (entries D t)).toRingHom.toMonoidHom v = character a t}
  zero_mem' := ⟨1,fun t => by rw [map_one,character_zero]⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r*s,fun t => by rw [map_mul,hr,hs,character_add]⟩
  neg_mem' := by
    rintro x ⟨r,hr⟩
    exact ⟨r⁻¹,fun t => by rw [map_inv,hr,character_neg]⟩

theorem effective_simple (D : System d) (i : Fin F.rank) : D.α i ∈ effective D := by
  refine ⟨(SplitMap.universal K F.rank i)⁻¹,fun t => ?_⟩
  rw [map_inv]
  change (SplitMap.tuple (SplitMap.eval K (entries D t)) i)⁻¹ = _
  rw [SplitMap.tuple_eval,entries,inv_inv]

theorem effective_root [Infinite K] (g : Geometry d) (hc : Function.Bijective (restriction d))
    (D : System d) (ha : a ∈ d.signedRoots) : a ∈ effective D := by
  have hs : AddSubmonoid.closure (d.roots : Set F.P) ≤ (effective D).toAddSubmonoid := by
    rw [g.support.positive.simple_closure (Finset.Subset.refl _)]
    apply AddSubmonoid.closure_le.mpr
    intro b hb
    obtain ⟨i,rfl⟩ := complete hc D hb
    exact effective_simple D i
  rcases (d.mem_signedRoots _).mp ha with h|h
  · exact hs (AddSubmonoid.subset_closure h)
  exact (effective D).neg_mem_iff.mp (hs (AddSubmonoid.subset_closure h))

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
