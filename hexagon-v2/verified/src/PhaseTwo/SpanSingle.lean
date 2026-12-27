import PhaseTwo.SpanShear

/-! # A single rank-one shear modulo the inactive component kernel -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


open CharTwo.Extension.Rigidity
variable {B : Block d W} {red : G.Reductive}

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.parameter (h : Moved d a b) (p : d.RootGroups) (q : F.Parameter a) :
    ∃ g : G.Point K, ∃ q' : F.Parameter b, ∀ t, g * q.u t * g⁻¹ = q'.u t := by
  obtain ⟨w,hw,rfl⟩ := h
  induction hw using Submonoid.closure_induction generalizing a with
  | mem s hs =>
    obtain ⟨c,hc,rfl⟩ := hs
    let r := p.root c hc
    let u := Parameter.conjBy q r.n (d.rootReflection c) r.implements (Root.n_sq r) rfl
    exact ⟨r.n,u,by intro t; rw [r.inv]; rfl⟩
  | one => exact ⟨1,q,fun t => by simp⟩
  | mul u v _ _ hu hv =>
    obtain ⟨g,k,hk⟩ := hv q
    obtain ⟨y,l,hl⟩ := hu k
    refine ⟨y*g,l,fun t => ?_⟩
    rw [← hl,← hk,mul_inv_rev]
    group

structure Away (B : Block d W) (H : Subgroup (G.Point K)) : Prop where
  normal : ∀ g ∈ H, ∀ t : G.Point K, t*g*t⁻¹ ∈ H
  off : ∀ c ∈ d.roots, ¬ B.inside c → ∀ r : d.Root c, r.n ∈ H

def Single (D : LineData B) (H : Subgroup (G.Point K)) (n : G.Point K) : Prop :=
  ∃ (g : G.Point K) (t : K), ∃ k ∈ H, n = g * D.r.plus.u t * g⁻¹ * k

variable {H : Subgroup (G.Point K)} {D : LineData B} {n : G.Point K}

omit [Algebra.FiniteType K A] in
theorem Single.of_mem (D : LineData B) (hn : n ∈ H) : Single D H n :=
  ⟨1,0,n,hn,by rw [D.r.plus.zero,inv_one,one_mul,one_mul,one_mul]⟩

omit [Algebra.FiniteType K A] in
theorem Single.conj (h : Single D H n) (hk : Away B H) (u : G.Point K) :
    Single D H (u*n*u⁻¹) := by
  obtain ⟨g,t,k,hm,rfl⟩ := h
  exact ⟨u*g,t,_,hk.normal k hm u,by group⟩

omit [Algebra.FiniteType K A] in
theorem Single.mul (h : Single D H n) (hk : Away B H) {u : G.Point K} (hu : u ∈ H) :
    Single D H (u*n) := by
  obtain ⟨g,t,k,hm,rfl⟩ := h
  let y := g * D.r.plus.u t * g⁻¹
  exact ⟨g,t,_,H.mul_mem (hk.normal _ hu y⁻¹) hm,by unfold y; group⟩

theorem LineData.single (D : LineData B) (H : Subgroup (G.Point K)) (ha : B.short a)
    (r : d.Root a) : Single D H r.n := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  obtain ⟨g,q,hq⟩ := (B.short_move (B.short_neg ha) D.peak.short).parameter
    (rank.rootGroups hd) r.minus
  obtain ⟨t,ht⟩ := Parameter.unique_up_to_scale rank.support hd rank (B.signed D.peak.short.1)
    q D.r.plus D.plus
  refine ⟨r.plus.u 1 * g⁻¹,t*1,1,H.one_mem,?_⟩
  rw [← ht,← hq,mul_one,r.representative]
  have he : (r.plus.u 1)⁻¹ = r.plus.u 1 := Parameter.involution _ _
  rw [mul_inv_rev,he]
  group

variable {B' : Block d (orbitSpan x.val)} (P : Packet red d x)

def Packet.liftRoot (i : P.C) := (P.p.root i.val (P.cascade.sub i.property)).n

theorem Packet.single_list (D : LineData B') (hn : ¬ B'.flat) (hk : Away B' H)
    {l : List P.C} (hl : l.Nodup) : Single D H (l.map P.liftRoot).prod := by
  induction l with
  | nil => exact Single.of_mem D H.one_mem
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.prod_cons]
    by_cases hm : B'.inside i.val
    · have ht : (l.map P.liftRoot).prod ∈ H := by
        apply H.list_prod_mem
        intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        have hne : ¬ B'.inside j.val := fun h => hi
          ((Subtype.ext (P.unique B' hn i.property j.property hm h) : i = j) ▸ hj)
        exact hk.off j.val (P.cascade.sub j.property) hne _
      obtain ⟨g,t,k,hk,he⟩ := D.single H ⟨hm,P.active i.property⟩
        (P.p.root i.val (P.cascade.sub i.property))
      exact ⟨g,t,_,H.mul_mem hk ht,by rw [Packet.liftRoot,he,mul_assoc]⟩
    exact (ih hl).mul hk (hk.off i.val (P.cascade.sub i.property) hm _)

include P in
theorem Packet.single (D : LineData B') (hn : ¬ B'.flat) (hk : Away B' H)
    (g : G.Point K) : Single D H (g * (expPoint red x).val * g⁻¹) := by
  obtain ⟨u,hu⟩ := isConj_iff.mp P.group.symm
  rw [← hu]
  exact ((P.single_list D hn hk (Finset.nodup_toList P.C.attach)).conj hk u).conj hk g

end
end PhaseTwo.Span
