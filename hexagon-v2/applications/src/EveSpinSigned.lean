import EveSpinWitness
import TFBridgeFamilies

/-! A witness-level strengthening of AxisImage.SignedImage. The conjunction
under its existentials is named here solely to state a transport result. The
definitional equivalence with the imported target is checked by Iff.rfl. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open Direct (exponents)
variable [IsAlgClosed K] {a : Axis π}

/-- The clauses of TFBridgeSigned, lines 57–90, at specified witnesses. -/
def SignedAt (E : Identification a) (r : ℕ) (J : G.Flag) (d : J.Data) (g : G.Point K)
    (w : J.P ≃ₗ[ℤ] J.P) (c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n) (k : Fin n) (y : J.Y) : Prop :=
  J.rank = n ∧ k.val = 0 ∧ c y = -unitVector k ∧
  Swaps r (toMatrix (π.point g)) ∧ g⁻¹ = g ∧ J.Implements g w.toLinearMap ∧
  WeylInvolution d w ∧ w.toLinearMap ∈ d.reflections ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (v : J.Y) (z : Sˣ) i (b : Bool),
    (toMatrix (π.point (J.T.splitMap.hom S (fun j => z ^ v j)))).mulVec (slot S alt i b) =
      (if b then (z ^ exponents k (c v) i)⁻¹ else z ^ exponents k (c v) i).val •
        slot S alt i b) ∧
  (∀ v i, exponents k (c (dualMap w.toLinearMap v)) i =
    if i.val < r then -exponents k (c v) i else exponents k (c v) i) ∧
  (exponents k (c y) = fun i => if i = k then 2 else 0) ∧
  (∀ b, pair (w b) y = -pair b y) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (z : Sˣ) (hz : z.val^2 = 1),
    (along J y).hom S (fun _ => z) = a.point z.val hz) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (z : Sˣ),
    (along J y).hom S (fun _ => z) ∈ ((SpringerDifferenceTorus.difference w).hom S).range ↔
      r < n ∨ ∃ s : Sˣ, s^2 = z) ∧
  (r = n → a.point (unitJet K) (unitJet_sq K) ∈ Translation.minus π J w (DualRing K) ∧
    a.point (unitJet K) (unitJet_sq K) ∉
      ((SpringerDifferenceTorus.difference w).hom (DualRing K)).range) ∧
  (∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R), π.point x = 1 →
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (p : R →ₐ[K] S),
      OrbitOpen.Fppf p.toRingHom ∧
      Point.extend p x ∈ ((SpringerDifferenceTorus.difference w).hom S).range) ∧
  RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
    RingHom.ker (along J y).pull.toRingHom ∧
  RingHom.ker (along J y).pull.toRingHom ≤ (SchemeKernel.equations π).ideal ∧
  RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
    (SchemeKernel.equations π).ideal ∧
  LieTranslation.minus π J w = π.tangent.ker ∧
  (∀ (S : Type) [CommRing S] [Algebra K S],
    Translation.minus π J w S = (π.point (R := S)).ker) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
    x ∈ Translation.minus π J w S ↔ ∃! s : S, s^2 = 1 ∧
      (E.equiv S x).val = algebraMap S (Clifford.algebra n alt S) s

theorem signed_iff (E : Identification a) (r : ℕ) :
    SignedImage E r ↔ ∃ J d g w c k y, SignedAt E r J d g w c k y := Iff.rfl

variable {E : Identification a} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

theorem SignedAt.coordinates (q : SignedAt E r J d g w c k y) :
    Slots π J.T false (weights c k) ∧ Axes (weights c k) ∧ Prefix (weights c k) r w := by
  obtain ⟨_,_,_,hg,_,hw,_,_,ht,_⟩ := q
  have h : ChartTest π J.T c k := by
    intro v z i b
    have e := ht K v z i b
    rw [J.T.splitMap_ground] at e
    exact e
  exact ⟨h.slots,weights_axes c k,h.slots.signs hg hw⟩

variable [Algebra.FiniteType K A]

theorem SignedAt.original (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (x : Null G) (hx : project π x.val = printed K n r alt) :
    (OpenAt J g ↔ ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) ∧
    (OpenCell J (expPoint red x).val g ↔ ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) ∧
    (Based alt d (weights c k) → WedgeCell π red J g w r false) := by
  obtain ⟨h,h₂,hs⟩ := q.coordinates
  obtain ⟨_,_,_,hg,hi,hw,_⟩ := q
  exact ⟨h.open_iff red hπ h₂ hs hw hi d,h.cell_iff red hπ hl hr he h₂ hg hw hi d x false hx,
    fun hb => h.wedge_cell red hπ hl hr he h₂ hb hg hw hi⟩

theorem SignedAt.ordered (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∃ d' : D.Data, SignedAt E r D d' g w c k y ∧ Based alt d' (weights c k) ∧
        WedgeCell π red D g w r false := by
  obtain ⟨h,h₂,_⟩ := q.coordinates
  obtain ⟨hR,hk,hy,hg,hi,hw,_,_,ht⟩ := q
  obtain ⟨B,C,hB,hC,hBC,d',hb,hw',hi',hr',hc⟩ := h.reflag red hπ hl hr he h₂ hg hw hi
  exact ⟨B,C,hB,hC,hBC,d',⟨hR,hk,hy,hg,hi,hw',hi',hr',ht⟩,hb,hc⟩

def SignedWedge (E : Identification a) (red : G.Reductive) (r : ℕ) : Prop :=
  ∃ J d g w c k y, SignedAt E r J d g w c k y ∧ Based alt d (weights c k) ∧
    WedgeCell π red J g w r false

theorem signed_wedge (E : Identification a) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    SignedWedge E red r := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := (signed_iff E r).mp (signed_image E red hπ hl hr he)
  obtain ⟨_,_,_,_,_,d',q⟩ := h.ordered red hπ hl hr he
  exact ⟨_,d',_,_,_,_,_,q⟩

theorem SignedWedge.forget {red : G.Reductive} (h : SignedWedge E red r) :
    SignedImage E r := by
  obtain ⟨J,d,g,w,c,k,y,q,_⟩ := h
  exact (signed_iff _ _).mpr ⟨J,d,g,w,c,k,y,q⟩

#print axioms signed_iff
#print axioms SignedAt.coordinates
#print axioms SignedAt.original
#print axioms SignedAt.ordered
#print axioms signed_wedge
#print axioms SignedWedge.forget
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
