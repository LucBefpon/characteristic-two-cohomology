import PhaseTwo.CoverAscentWords

/-!
# A maximal torus with commutator values on all test algebras

Over an algebraically closed field the simple coroots give coordinates
on a maximal torus of a semisimple simply connected group. Evaluations
of their words identify its generic Laurent point. Specializing gives
membership in the abstract commutator subgroup over every test algebra.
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
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
variable {F : G.Flag} {d : F.Data} {a : F.P}
variable [CharP K 2] [IsAlgClosed K]
variable [Algebra.FiniteType K A]

theorem simple_word (red : G.Reductive) (d : F.Data) (z : Node d → Rˣ) :
    ∃ x ∈ _root_.commutator (G.Point R), ∀ f : R →ₐ[K] K,
      Point.extend f x = scTorusMap d K (fun i => Units.map f.toRingHom.toMonoidHom (z i)) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let P : G.Point R →* ((R →ₐ[K] K) → G.Point K) :=
    { toFun := fun x f => Point.extend f x
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  let Q : ((R →ₐ[K] K) → TorusPoints K F.rank) →* ((R →ₐ[K] K) → G.Point K) :=
    { toFun := fun t f => F.T.τ (t f)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  let v : Node d → (R →ₐ[K] K) → TorusPoints K F.rank := fun i f =>
    cocharacter (d.coroot i.val) (Units.map f.toRingHom.toMonoidHom (z i))
  have hm : ∏ i, v i ∈ ((_root_.commutator (G.Point R)).map P).comap Q := by
    apply Subgroup.prod_mem
    intro i _
    obtain ⟨x,hx,he⟩ := coroot_member (p.root _ (node_root i)) (node_root i) (z i)
    exact ⟨x,hx,funext he⟩
  obtain ⟨x,hx,he⟩ := hm
  refine ⟨x,hx,fun f => ?_⟩
  have ht : (∏ i, v i) f = corootProduct d K
      (fun i => Units.map f.toRingHom.toMonoidHom (z i)) := by
    funext j
    rw [Finset.prod_apply,Finset.prod_apply]
    rfl
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,← ht]
  exact congrFun he f

open SplitMap
variable {r : ℕ}

theorem simple_laurent (red : G.Reductive) (d : F.Data) (z : Node d → (Laurent K r)ˣ) :
    scTorusMap d (Laurent K r) z ∈ _root_.commutator (G.Point (Laurent K r)) := by
  obtain ⟨x,hx,he⟩ := simple_word red d z
  have h : x = scTorusMap d (Laurent K r) z := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply laurent_ext
    intro t
    change (Point.extend (eval K t) x).eval a =
      (Point.extend (eval K t) (scTorusMap d (Laurent K r) z)).eval a
    rw [he,scTorusMap_natural]
  exact h ▸ hx

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem specialize_word (s : G.SplitMap r)
    (h : s.hom (Laurent K r) (universal K r) ∈ _root_.commutator (G.Point (Laurent K r)))
    (t : Fin r → Rˣ) : s.hom R t ∈ _root_.commutator (G.Point R) := by
  have hh := map_mem (Point.extend (eval K t)) h
  rw [s.natural] at hh
  change s.hom R (tuple (eval K t)) ∈ _ at hh
  rwa [tuple_eval] at hh

theorem hull_inverse (hs : Semisimple G) :
    ∃ e : G.Isomorphism (Hull.scheme (_root_.commutator (G.Point K))),
      (Hull.incl _).comp e.hom = Hom.id G := by
  let H := _root_.commutator (G.Point K)
  have hh : (Hull.incl H).ClosedImmersion := Hull.onto H
  have hi : (Hom.id G).ClosedImmersion := fun a => ⟨a,rfl⟩
  obtain ⟨u,v,h,_,hl,hr⟩ := hi.unique_of_range hh (by
    intro S _ _
    apply Subgroup.ext
    intro x
    rw [Hull.points]
    refine ⟨fun _ a ha => ?_,fun _ => ⟨x,rfl⟩⟩
    have hz : a = 0 := G.separating_of_smooth hs.reductive.smooth fun g =>
      (ha g (by change g ∈ _root_.commutator (G.Point K); rw [hs.perfect]; exact Subgroup.mem_top g)).trans (map_zero g.eval).symm
    rw [hz,map_zero])
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem torus_word (hs : Semisimple G) (hc : SimplyConnected G) :
    ∃ (r : ℕ) (T : G.Torus r), T.Maximal ∧ ∀ (S : Type) [CommRing S] [Algebra K S]
      (t : Fin r → Sˣ), T.splitMap.hom S t ∈ _root_.commutator (G.Point S) := by
  obtain ⟨F⟩ := flag_existence K G hs.reductive
  obtain ⟨d⟩ := F.data_exists hs.reductive
  obtain ⟨e,he⟩ := hull_inverse hs
  have h : SchemeCover e.hom := ⟨hs.reductive,isogeny_of_iso e,hc⟩
  obtain ⟨q⟩ := h.based hs.reductive d
  refine ⟨_,q.T,q.maximal,fun S _ _ t => specialize_word q.T.splitMap ?_ t⟩
  let r := Fintype.card (Node d)
  have hu := q.over_all (universal K r)
  change ((Hull.incl _).comp e.hom).point (q.T.splitMap.hom (Laurent K r) (universal K r)) = _ at hu
  rw [he] at hu
  change q.T.splitMap.hom (Laurent K r) (universal K r) = _ at hu
  rw [hu]
  exact simple_laurent hs.reductive d _

end
end PhaseTwo.CoverAscent
