import PhaseTwo.CoverAscentExtension

/-!
# The generic torus test for geometric simple connectedness

A point lifting the generic Laurent point, normalized at the identity,
is automatically a homomorphism on the entire split torus. Every
central isogeny lifts abstract commutators by faithful descent.
-/
namespace PhaseTwo.CoverAscent
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}
open SplitMap
open _root_.PhaseTwo.Rep

variable {r : ℕ}

theorem specialize_torus (f : G.SplitMap r) (t : Fin r → Rˣ) :
    Point.extend (eval K t) (f.hom (Laurent K r) (universal K r)) = f.hom R t := by
  rw [f.natural]
  exact congrArg (f.hom R) (tuple_eval t)

variable [IsAlgClosed K]

theorem lift_torus (hπ : CentralIsogeny π) (f : G.SplitMap r)
    (hw : f.hom (Laurent K r) (universal K r) ∈ _root_.commutator (G.Point (Laurent K r))) :
    ∃ s : Y.SplitMap r, ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin r → Sˣ),
      π.point (s.hom S t) = f.hom S t := by
  obtain ⟨x,hx⟩ := covers hπ hw
  let u := Point.extend (eval K (1 : Fin r → Kˣ)) x
  have hu : π.point u = 1 := by
    unfold u
    rw [CoverCommutator.extend_point,hx,specialize_torus,map_one]
  let y := x * (base (Laurent K r) u)⁻¹
  have h₁ : Point.extend (eval K (1 : Fin r → Kˣ)) y = 1 := by
    unfold y
    rw [map_mul,map_inv,extend_base]
    exact mul_inv_cancel u
  have hy (S : Type) [CommRing S] [Algebra K S] (t : Fin r → Sˣ) :
      π.point (Point.extend (eval K t) y) = f.hom S t := by
    have ho : π.point (base S u) = 1 := by
      change base S (π.point u) = _
      rw [hu,base_one]
    unfold y
    rw [map_mul,map_inv,extend_base,map_mul,map_inv,ho,inv_one,mul_one]
    rw [CoverCommutator.extend_point,hx,specialize_torus]
  have hm (S : Type) [CommRing S] [Algebra K S] (a b : Fin r → Sˣ) :
      π.point (Point.extend (eval K (a*b)) y) =
      π.point (Point.extend (eval K a) y * Point.extend (eval K b) y) := by
    rw [map_mul π.point,hy,hy,hy,map_mul]
  let s : Y.SplitMap r :=
    { hom := fun S _ _ =>
        { toFun := fun t => Point.extend (eval K t) y
          map_one' := by
            have h := ltorus_mul hπ y h₁ hm (R := S) 1 1
            rw [one_mul] at h
            exact mul_left_cancel (h.symm.trans (mul_one _).symm)
          map_mul' := ltorus_mul hπ y h₁ hm }
      natural := fun p t => ltorus_extend y p t }
  exact ⟨s,hy⟩

variable [CharP K 2] [Algebra.FiniteType K A]

theorem simply_of_torus (red : G.Reductive) {T : G.Torus r} (hT : T.Maximal)
    (hw : T.splitMap.hom (Laurent K r) (universal K r) ∈
      _root_.commutator (G.Point (Laurent K r))) : SimplyConnected G := by
  intro B _ _ _ Y ρ redY hρ
  obtain ⟨s,hs⟩ := lift_torus hρ T.splitMap hw
  exact split_isogeny redY red hρ hT s fun t => (hs K t).trans (DFunLike.congr_fun T.splitMap_ground t)

theorem closed_ascent (hs : Semisimple G) (hc : SimplyConnected G)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    SimplyConnected (G.extendField L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  obtain ⟨r,T,hT,hw⟩ := extended_torus_word L hs hc
  exact simply_of_torus (hs.reductive.extendField L) hT (hw _ _)

end
end PhaseTwo.CoverAscent
