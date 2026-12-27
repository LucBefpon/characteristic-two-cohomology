import TFBridgeLift
import TFBridgeKernel

/-!
# The common signed-axis image, in all ranks

Construct the torus, flag, Weyl involution and cocharacter together.
The signs are specified on the actual projected integral lattice and
the projection formula is evaluated on all test algebras.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit
open Clifford
open Direct (exponents)
open _root_.PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
    {π : G.Hom (special K n alt)} {a : Axis π} {F : G.Flag}
    {w : F.P ≃ₗ[ℤ] F.P} {g : G.Point K}

/-- Read the integral sign on every projected cocharacter from the eᵢ column. -/
theorem signed_exponents (h : Swaps r (toMatrix (π.point g)))
    (hw : F.Implements g w.toLinearMap) (p : F.Y → Fin n → ℤ)
    (proj : ∀ (v : F.Y) (u : Kˣ) i (b : Bool),
      (toMatrix (π.point (F.T.τ (fun j => u ^ v j)))).mulVec (slot K alt i b) =
        (if b then (u ^ p v i)⁻¹ else u ^ p v i).val • slot K alt i b)
    (v : F.Y) (i : Fin n) :
    p (dualMap w.toLinearMap v) i = if i.val < r then -p v i else p v i := by
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro u
  have e := signed_slot h hw (fun j => u ^ v j) i false (proj v u i (turn r i false))
  have act : torusAct w.toLinearMap (fun j => u ^ v j) =
      (fun j => u ^ dualMap w.toLinearMap v j) := pull_cochar w.toLinearMap v u
  rw [act,proj] at e
  have ee := congrFun e (.inl (Minors.e i))
  simp only [Bool.false_eq_true,ite_false,slot,E,Pi.smul_apply,Pi.single_eq_same,
    smul_eq_mul,mul_one] at ee
  have he : u ^ p (dualMap w.toLinearMap v) i =
      u ^ (if i.val < r then -p v i else p v i) := by
    apply Units.ext
    by_cases hi : i.val < r <;> simpa [turn,hi,zpow_neg] using ee
  rw [zpow_sub,he,mul_inv_cancel]

/-- A named conjunction of conclusions, all on the original scheme, its
released difference map, its projection and its Clifford identification. -/
def SignedImage (e : Identification a) (r : ℕ) : Prop :=
  ∃ (F : G.Flag) (d : F.Data) (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P)
      (c : F.Y ≃ₗ[ℤ] Lattice n) (k : Fin n) (y : F.Y),
    F.rank = n ∧ k.val = 0 ∧ c y = -unitVector k ∧
    Swaps r (toMatrix (π.point g)) ∧ g⁻¹ = g ∧ F.Implements g w.toLinearMap ∧
    WeylInvolution d w ∧ w.toLinearMap ∈ d.reflections ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (v : F.Y) (u : Sˣ) i (b : Bool),
      (toMatrix (π.point (F.T.splitMap.hom S (fun j => u ^ v j)))).mulVec (slot S alt i b) =
        (if b then (u ^ exponents k (c v) i)⁻¹ else u ^ exponents k (c v) i).val •
          slot S alt i b) ∧
    (∀ v i, exponents k (c (dualMap w.toLinearMap v)) i =
      if i.val < r then -exponents k (c v) i else exponents k (c v) i) ∧
    (exponents k (c y) = fun i => if i = k then 2 else 0) ∧
    (∀ b, pair (w b) y = -pair b y) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
      (along F y).hom S (fun _ => u) = a.point u.val hu) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ),
      (along F y).hom S (fun _ => u) ∈ ((SpringerDifferenceTorus.difference w).hom S).range ↔
        r < n ∨ ∃ z : Sˣ, z^2 = u) ∧
    (r = n → a.point (unitJet K) (unitJet_sq K) ∈ Translation.minus π F w (DualRing K) ∧
      a.point (unitJet K) (unitJet_sq K) ∉
        ((SpringerDifferenceTorus.difference w).hom (DualRing K)).range) ∧
    (∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R), π.point x = 1 →
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (p : R →ₐ[K] S),
        OrbitOpen.Fppf p.toRingHom ∧
        Point.extend p x ∈ ((SpringerDifferenceTorus.difference w).hom S).range) ∧
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      RingHom.ker (along F y).pull.toRingHom ∧
    RingHom.ker (along F y).pull.toRingHom ≤ (SchemeKernel.equations π).ideal ∧
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      (SchemeKernel.equations π).ideal ∧
    LieTranslation.minus π F w = π.tangent.ker ∧
    (∀ (S : Type) [CommRing S] [Algebra K S],
      Translation.minus π F w S = (π.point (R := S)).ker) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
      x ∈ Translation.minus π F w S ↔ ∃! s : S, s^2 = 1 ∧
        (e.equiv S x).val = algebraMap S (Clifford.algebra n alt S) s

variable [Algebra.FiniteType K A]

theorem signed_image (e : Identification a) (red : G.Reductive) (hp : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) : SignedImage e r := by
  let k : Fin n := ⟨0,by omega⟩
  have h₂ : alt = true → 2 ≤ n := by
    intro h
    obtain ⟨s,hs⟩ := he h
    omega
  obtain ⟨T,hT,ht,hm⟩ := marked_torus e k h₂
  obtain ⟨B,C,hB,hC,hBC⟩ := T.opposite_pair (T.structureCriteria red hT) red
  let F : G.Flag := ⟨n,T,hT,B,C,hB,hC,hBC⟩
  obtain ⟨d⟩ := F.data_exists red
  have ground (t) i b : (toMatrix (π.point (T.τ t))).mulVec (slot K alt i b) =
      (if b then (Direct.multiplier k t i)⁻¹ else Direct.multiplier k t i).val • slot K alt i b := by
    have h := ht K t i b
    rw [T.splitMap_ground] at h
    exact h
  have diag (t) : Diagonal (π.point (F.T.τ t)) := fun i b => ⟨_,ground t i b⟩
  obtain ⟨g,w,hg,hi,hw,hd⟩ := normalizer a red hp diag hr he
  let y : F.Y := -unitVector k
  have proj (u : Kˣ) i b :
      (toMatrix (π.point (F.T.τ (fun j => u ^ y j)))).mulVec (slot K alt i b) =
        (squareWeight k i b u).val • slot K alt i b := by
    exact (ground (fun j => u ^ (-unitVector k) j) i b).trans (by rw [projected_axis])
  have inv := inverted a hg hw (k := k) (show 0 < r from hl) y proj
  have on_axis (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1) :
      (along F y).hom S (fun _ => u) = a.point u.val hu := by
    have hu' : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Units.ext (show u.val*u.val = 1 by rwa [← sq]))
    change T.splitMap.hom S (fun j => u ^ (-unitVector k) j) = _
    rw [negative_tuple,hu',hm S u hu]
  have hline := whole_line a y inv
  have haxis := axis_ideal a (along F y) on_axis
  have hk := hline.trans haxis
  let c : F.Y ≃ₗ[ℤ] Lattice n := LinearEquiv.refl ℤ (Lattice n)
  have hsigns : ∀ v i, exponents k (c (dualMap w.toLinearMap v)) i =
      if i.val < r then -exponents k (c v) i else exponents k (c v) i := by
    apply signed_exponents hg hw (fun v => exponents k (c v))
    intro v u i b
    exact (ground (fun j => u ^ v j) i b).trans (by rw [Direct.cocharacter_map]; rfl)
  have ht₀ : k.val < r := hl
  have hneg := integral_sign y inv
  refine ⟨F,d,g,w,c,k,y,rfl,rfl,rfl,hg,hi,hw,(hd d).1,(hd d).2,?_,hsigns,
    exponent_axis k,hneg,on_axis,fun S _ _ u => pointwise c hsigns ht₀ y rfl u,
    fun heq => ⟨?_,jet_obstruction c hsigns a ht₀ heq y rfl on_axis⟩,
    fun R _ _ x hx => kernel_lift a w y hneg on_axis x hx,hline,haxis,hk,
    (lie_iff w a).mpr hk,(minus_eq_iff π w).mpr hk,fun S _ _ x => scalar_test w e hk x⟩
  · intro S _ _ v u i b
    exact (ht S (fun j => u ^ v j) i b).trans (by rw [Direct.cocharacter_map]; rfl)
  rw [(minus_eq_iff π w).mpr hk (DualRing K)]
  exact a.killed _

attribute [local instance] Direct.finite

theorem direct_signed (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hn : 0 < n) (h₂ : alt = true → 2 ≤ n)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    SignedImage (Direct.comparison K hn h₂) r :=
  signed_image (Direct.comparison K hn h₂) (Direct.isogeny K hn h₂).2
    (Direct.isogeny K hn h₂).1 hl hr he

#print axioms signed_exponents
#print axioms signed_image
#print axioms direct_signed
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
