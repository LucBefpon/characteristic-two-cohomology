import PhaseTwo.RepArc

/-!
# Global uniqueness of integration

After restricting a candidate line through a Levi cascade, equivariance
gives both stabilizer invariance and homogeneity. Apply the existing
uniqueness theorem on the dense Levi orbit to that line. Every point is
a translate of such a cascade, so the resulting equality is global.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

theorem cascade_line_unique (red : G.Reductive) (r : d.CascadeParameters)
    (hx : G.rsq r.X = 0) (c : G.Arc K) (hc : c.tangent = r.X)
    (hf : ∀ g : G.Point K, localAd g r.X = r.X →
      ∀ t : K, g * c.specialize t * g⁻¹ = c.specialize t) (hδ : c.Dilates d) :
    ∀ t : K, c.specialize t = (expPoint red (scale ⟨r.X,hx⟩ t)).val := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hs,he⟩ := r.extend red
  have hex := hs.lattice rank.central
  have hp := hs.support.signed.positive
  have hw := (hs.longestRepresentative rank.central).involutive
  have himp := hs.longest rank.central
  have hopp := hs.conjugates rank.central
  let fr := buildNCompatFrame p hs hd rank himp
  have hX : (p.curve (hs.support.strong p)).tangent = r.X := (r.realizes he).2.2 _
  have ht : velocity (p.curve (hs.support.strong p)) = (⟨r.X,hx⟩ : Null G) := Subtype.ext hX
  have hu := expPoint_unique_on_open_orbit fr red r hs he hd rank hex hp hw himp hopp c
    (hc.trans hX.symm) (fun g hg => hf g (by rwa [hX] at hg)) hδ
  intro t
  rw [← ht]
  exact (hu t).trans ((expPoint_line_X fr red r hs he hd rank hex hp hw himp hopp t).symm)

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
  {E : Null G → {g : G.Point K // g ^ 2 = 1}}

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem lifted_equivariance (hi : ι.ClosedImmersion) (he : IntegrationEquivariant E)
    {x : Null L} {b : L.Arc K}
    (hb : ∀ t : K, ι.point (b.specialize t) = (E (scale (lieImage ι x) t)).val)
    {g : L.Point K} {a : K} (hg : localAd g x.val = a • x.val) (t : K) :
    g * b.specialize t * g⁻¹ = b.specialize (a*t) := by
  have htr : tr (scale (lieImage ι x) t) (ι.point g) = scale (lieImage ι x) (a*t) := by
    apply Subtype.ext
    change localAd (ι.point g) (t • ι.tangent x.val) = (a*t) • ι.tangent x.val
    rw [map_smul,← Hom.adjoint_map,hg,map_smul,smul_smul,mul_comm]
  apply hi.injective
  rw [map_mul,map_mul,map_inv,hb,hb,← he _ _,htr]

theorem unique_at_levi (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (he : IntegrationEquivariant E) (ha : IntegrationLines E)
    (r : dL.CascadeParameters) (hx : L.rsq r.X = 0) :
    E (lieImage ι ⟨r.X,hx⟩) = expPoint red (lieImage ι ⟨r.X,hx⟩) := by
  let X : Null L := ⟨r.X,hx⟩
  obtain ⟨b,hb,hb'⟩ := levi_arc redL hι he ha X
  have hf (g : L.Point K) (hg : localAd g r.X = r.X) (t : K) :
      g * b.specialize t * g⁻¹ = b.specialize t := by
    have h : localAd g X.val = (1 : K) • X.val := by rw [one_smul]; exact hg
    simpa only [one_mul] using lifted_equivariance hι.1 he hb' h t
  have hδ : b.Dilates dL := by
    intro z t
    have h := lifted_equivariance hι.1 he hb' ((r.formulas redL).scale z) t
    rwa [inv_inv] at h
  have hu := cascade_line_unique redL r hx b hb hf hδ 1
  have h₁ : scale X 1 = X := Subtype.ext (one_smul K X.val)
  have h₂ : scale (lieImage ι X) 1 = lieImage ι X := Subtype.ext (one_smul K _)
  apply Subtype.ext
  change (E (lieImage ι X)).val = (expPoint red (lieImage ι X)).val
  calc
    _ = ι.point (b.specialize 1) := h₂ ▸ (hb' 1).symm
    _ = ι.point (expPoint redL X).val := by rw [hu,h₁]
    _ = _ := (expPoint_levi redL red ι hι X).symm

theorem expPoint_unique (red : G.Reductive)
    (he : IntegrationEquivariant E) (ha : IntegrationLines E) : E = expPoint red := by
  funext x
  obtain ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,g,hg⟩ := lie_representative red x
  obtain ⟨_,hx,_⟩ := r.manuscript redL
  let X : Null L := ⟨r.X,hx⟩
  have htr : x = tr (lieImage ι X) g := Subtype.ext hg
  rw [htr]
  apply Subtype.ext
  exact (he _ _).trans (by
    rw [unique_at_levi red redL hι he ha r hx]
    exact (expPoint_equivariant red g (lieImage ι X)).symm)

theorem unique_integration_arcs (red : G.Reductive) :
    ∃! f : Null G → {g : G.Point K // g ^ 2 = 1},
      IntegrationEquivariant f ∧ IntegrationLines f :=
  ⟨expPoint red,⟨expPoint_equivariant red,integration_arc red⟩,
    fun _ h => expPoint_unique red h.1 h.2⟩

end PhaseTwo.Rep
