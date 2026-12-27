import PhaseTwo.ManuscriptEarlySpecialScalarOrbitProjection
import PhaseTwo.RepDOpenPair

/-! # Descent between represented open orbits -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open CharTwo.OrbitOpen
namespace QuotientOrbit
variable {P Q X Y : Target K}

omit [CharP K 2] [IsAlgClosed K] in
private theorem descends {m : Morphism P X} {f : Morphism P Q} {t : Morphism Q Y}
    (hf : Covered f) (ht : Covered t) (hc : Constant (t.comp f) m) :
    ∃ z : Morphism Y X, z.comp (t.comp f) = m := by
  obtain ⟨a,ha,_⟩ := hf.quotient (φ := m) (fun x y h => hc _ _ (congrArg t.app h))
  have e {D : Type} [CommRing D] [Algebra K D] (v : P.obj D) : a.app (f.app v) = m.app v :=
    congrArg (fun z : Morphism P X => z.app v) ha
  have h : Constant t a := by
    intro D _ _ x y hxy
    obtain ⟨B,_,_,u,r,hu,hr,_⟩ := hf x
    obtain ⟨C,_,_,v,s,hv,hs,_⟩ := hf (Q.map u y)
    apply X.injective u hu
    apply X.injective v hv
    rw [a.nat,a.nat,a.nat,a.nat,hs,hr,f.nat,e,e]
    apply hc
    change t.app (f.app _) = t.app (f.app _)
    rw [← f.nat,← hr,← hs,← t.nat,← t.nat,← t.nat,← t.nat,hxy]
  obtain ⟨z,hz,_⟩ := ht.quotient h
  exact ⟨z,show (z.comp t).comp f = m by rw [hz,ha]⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem comparison {m : Morphism P X} {f : Morphism P Q} {t : Morphism Q Y}
    (hm : Covered m) (hf : Covered f) (ht : Covered t)
    (he : ∀ {D : Type} [CommRing D] [Algebra K D] (g h : P.obj D),
      m.app g = m.app h ↔ t.app (f.app g) = t.app (f.app h)) :
    ∃ (u : Morphism X Y) (v : Morphism Y X),
      u.comp m = t.comp f ∧
      (∀ (D : Type) [CommRing D] [Algebra K D] (x : X.obj D), v.app (u.app x) = x) ∧
      ∀ (D : Type) [CommRing D] [Algebra K D] (y : Y.obj D), u.app (v.app y) = y := by
  obtain ⟨u,hu,_⟩ := hm.quotient (φ := t.comp f) (fun g h => (he g h).mp)
  obtain ⟨v,hv⟩ := descends hf ht (m := m) (fun g h => (he g h).mpr)
  let ix : Morphism X X := ⟨fun x => x,fun _ _ => rfl⟩
  let iy : Morphism Y Y := ⟨fun y => y,fun _ _ => rfl⟩
  have ex : v.comp u = ix := hm.epi (show v.comp (u.comp m) = m by rw [hu,hv])
  have ey : u.comp v = iy :=
    ht.epi (hf.epi (show u.comp (v.comp (t.comp f)) = t.comp f by rw [hv,hu]))
  exact ⟨u,v,hu,fun _ _ _ x => congrArg (fun z : Morphism X X => z.app x) ex,
    fun _ _ _ y => congrArg (fun z : Morphism Y Y => z.app y) ey⟩

end QuotientOrbit

end
end PhaseTwo.Manuscript.Special
