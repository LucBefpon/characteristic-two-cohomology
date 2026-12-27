import CharTwo.LocalCascadeTorus
import CharTwo.VertexPointCover

/-!
# Filling the local dimension bound at a root point

The numerical hypothesis uses the rank of the actual tangent
commutator and the cohomology of its actual centralizer quotient.
Comparison with the dimension of a closed family through the point
forces equality. Plane and specialization arguments then apply in
the original cohomology algebra.
-/

theorem CharTwo.Local.reduced_domain (R : Type) [CommRing R] [IsDomain R] :
    IsReduced R := inferInstance

namespace CharTwo.AffineGroup
open CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]

def ResidualBound (s : G.Smooth) (x : G.lie) (hx : G.rsq x = 0) (n : ℕ) : Prop :=
  IsDomain (G.quotientD x hx s).H ∧
    ↑(Module.finrank K (LinearMap.range (G.model.ad x))) +
      ringKrullDim (G.quotientD x hx s).H ≤ ↑n

def OffOrigin (G : AffineGroup K A) : Prop :=
  ∀ (x : G.lie) (hx : G.rsq x = 0), x ≠ 0 → IsReduced (G.PolyLocal x hx)

theorem zero_of_poly {x : G.lie} (h : Vertex.ZeroOf G.polyD (G.lieBasis.repr x)) : G.rsq x = 0 := by
  rw [← G.model_rsq]
  apply G.model.basis.ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply,← G.model.atVector_d_X]
  exact h i

theorem OffOrigin.points (h : G.OffOrigin) (x : G.Index → K) (hx : Vertex.ZeroOf G.polyD x)
    (hn : x ≠ 0) : IsReduced (Vertex.PointLocal hx) := by
  obtain ⟨v,rfl⟩ := G.lieBasis.equivFun.surjective x
  have hv : v ≠ 0 := by
    intro he
    rw [he,map_zero] at hn
    exact hn rfl
  exact h v (zero_of_poly (G := G) hx) hv

variable [IsAlgClosed K]

theorem OffOrigin.charts (h : G.OffOrigin) (i : G.Index) :
    IsReduced (Vertex.Local G.polyD {i}) := Vertex.reduced_charts_of_points h.points i

namespace LiesOn
variable {C : ClosedFamily G.polyD B} {s : G.Smooth} {x y : G.lie}
    {hx : G.rsq x = 0} {hy : G.rsq y = 0} {n : ℕ}

theorem full (h : ∀ (x : G.lie) (hx : G.rsq x = 0), LiesOn C x hx) : C.Full := by
  intro z hz
  apply mem_nilradical.mpr
  apply (Vertex.pointwise_zero_iff (D := G.polyD) _).mp
  intro u hu
  obtain ⟨v,rfl⟩ := G.lieBasis.equivFun.surjective u
  exact h v (zero_of_poly (G := G) hu) hz

variable [IsDomain B] (hl : LiesOn C x hx) (hb : ResidualBound s x hx n)
    (hd : ↑n ≤ ringKrullDim B)
include hl hb hd

theorem equality :
    IsDomain (G.PolyLocal x hx) ∧ ringKrullDim (G.PolyLocal x hx) = ↑n ∧
    ringKrullDim B = ↑n := by
  let := C.affine
  let := hb.1
  have he : ringKrullDim B ≤ ringKrullDim (G.PolyLocal x hx) :=
    C.squares.through K (maximal (R := G.polyD.H) (K := K) (rootPoint x hx)) hl
  have h₁ := (G.local_bound x hx s).trans hb.2
  exact ⟨(G.local_equality x hx s (hb.2.trans (hd.trans he))).1,
    le_antisymm h₁ (hd.trans he),le_antisymm (he.trans h₁) hd⟩

theorem propagate (h : Linked (R := G.polyD.H) (K := K) (rootPoint y hy) (rootPoint x hx)) :
    LiesOn C y hy := by
  let := C.affine
  obtain ⟨hdom,hdim,_⟩ := hl.equality hb hd
  let : IsDomain (At (R := G.polyD.H) (K := K) (rootPoint x hx)) := hdom
  exact h.propagate C.squares hl (hdim.le.trans hd)

theorem commuting (hy : G.rsq y = 0) (hc : G.model.ad x y = 0) : LiesOn C y hy :=
  hl.propagate hb hd
    (Linked.symm (G.model.linked_commuting (G.model_zero x hx) (G.model_zero y hy) hc))

theorem specialize_root
    (h : Degeneration (R := G.polyD.H) (K := K) (rootPoint y hy) (rootPoint x hx)) :
    LiesOn C y hy ∧ IsReduced (G.PolyLocal y hy) := by
  let := G.polyD.cohomology_finiteType
  let := Algebra.FiniteType.isNoetherianRing K G.polyD.H
  let : IsDomain (At (R := G.polyD.H) (K := K) (rootPoint x hx)) := (hl.equality hb hd).1
  let : IsReduced (At (R := G.polyD.H) (K := K) (rootPoint x hx)) :=
    Local.reduced_domain _
  exact ⟨hl.propagate hb hd h.linked,h.reduced⟩

end LiesOn

namespace Torus
variable {r : ℕ} {T : G.Torus r} {C : ClosedFamily G.polyD B}
    {s : G.Smooth} {n : ℕ}

def RootBounds (T : G.Torus r) (s : G.Smooth) (n : ℕ) : Prop :=
  ∀ (x : G.lie) (hx : G.rsq x = 0), T.RootVector x → ResidualBound s x hx n

theorem offzero [IsDomain B] (hc : T.SelfCentralizing) (hb : T.RootBounds s n)
    (hd : ↑n ≤ ringKrullDim B)
    (h : ∀ (x : G.lie) (hx : G.rsq x = 0), T.RootVector x → LiesOn C x hx)
    (hr : ∃ (x : G.lie), G.rsq x = 0 ∧ T.RootVector x) :
    C.Full ∧ G.OffOrigin ∧ IsDomain G.Cone ∧ ringKrullDim G.polyD.H = ↑n := by
  have hlim (y : G.lie) (hy : G.rsq y = 0) (hn : y ≠ 0) :
      LiesOn C y hy ∧ IsReduced (G.PolyLocal y hy) := by
    obtain ⟨x,hx,hr,⟨D⟩⟩ := T.root_limit hc hy hn
    exact (h x hx hr).specialize_root (hb x hx hr) hd D
  obtain ⟨x,hx,hr⟩ := hr
  have hx' := h x hx hr
  have hb' := hb x hx hr
  have hf : C.Full := by
    apply LiesOn.full (G := G)
    intro y hy
    by_cases hn : y = 0
    · subst y
      exact hx'.commuting hb' hd hy (map_zero _)
    exact (hlim _ hy hn).1
  exact ⟨hf, fun y hy hn => (hlim y hy hn).2, hf.domain,
    hf.dim.trans (hx'.equality hb' hd).2.2⟩

end Torus
end
end CharTwo.AffineGroup
