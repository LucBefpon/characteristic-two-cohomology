import PhaseTwo.ManuscriptEmbeddingLiftFamily
import PhaseTwo.ManuscriptEmbeddingLiftPower
import PhaseTwo.ManuscriptGorenstein

/-!
# Power lifting on the simply connected cover
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem upper_commutator (p : d.RootGroups) {t : G.Point K} (ht : t ∈ F.U) :
    t ∈ _root_.commutator (G.Point K) := by
  change t ∈ (_root_.commutator (G.Point K)).toSubmonoid
  refine Submonoid.closure_le.mpr ?_ (p.upper ht)
  rintro _ ⟨a,ha,x,rfl⟩
  exact (root_mem (p.root a ha) ha x).1

theorem covering_power (hs : Semisimple G) (hc : SimplyConnected G)
    {f : G.Point K → R} (hf : Regular f)
    (p : R →ₐ[K] S) {z : S} (hp : ∀ g, p (f g) = z) :
    ∃ (l : ℕ), 0 < l ∧ ∃ x : R, p x = z^l ∧
      ∀ t : G.Point K, ∀ φ : R →ₐ[K] R, (∀ g, f (t*g) = φ (f g)) → φ x = x := by
  let red := hs.reductive
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨ρ,hρ⟩ := ManuscriptGorenstein.half_sum hs hc d
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := rank.sectionData hd red
  have h : q.parameters.RootSpaces := rank.spaces hd
  have ht : ρ + ρ = d.rootSum := by
    rw [←two_zsmul]
    exact hρ
  obtain ⟨r,s,b⟩ := exists_pair red h rank.central hd ht
  exact b.power red h rank.central hd hf p hp

theorem lift_upper (red : G.Reductive) (d : F.Data) {p : R →ₐ[K] S}
    (he : X.Equivariant Y p) (hs : Function.Surjective p)
    {z : S} (hz : ∀ g ∈ F.U, Y.act g z = z) :
    ∃ l : ℕ, 0 < l ∧ ∃ x : R, p x = z^l ∧ ∀ g ∈ F.U, X.act g x = x := by
  obtain ⟨B,_,_,_,H,π,hπ,_⟩ := exists_based red d
  let i := (Hull.incl (_root_.commutator (G.Point K))).comp π
  have hh := semisimple_of_perfect hπ.reductive (isogeny_perfect hπ.reductive hπ.isogeny
    (hull_perfect red))
  obtain ⟨l,hl⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hv (z : S) : p (l z) = z := LinearMap.congr_fun hl z
  obtain ⟨n,hn,x,hx,hfix⟩ := covering_power hh hπ.simply ((family X Y l z).pull i)
    p (fun g => lift_image he hv z _)
  refine ⟨n,hn,x,hx,fun u hu => ?_⟩
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have h₁ := upper_commutator (rank.rootGroups hd) hu
  obtain ⟨t,ht⟩ := hπ.isogeny.point_surjective (Hull.member _ h₁)
  have he' : i.point t = u := congrArg (Hull.incl _).point ht
  apply hfix t (X.act u)
  intro g
  rw [map_mul,he']
  exact lift_translate X l (hz u hu) _

end
end PhaseTwo.ManuscriptEmbedding.Lift
