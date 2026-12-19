import CharTwo.LocalPerpRank

/-!
# Restricting characters to the perpendicular subgroup

An integral character restriction that identifies the positive
roots and their pairings pulls a cascade back to the indicated
subsystem. The resulting dimension count uses the actual rank
in the subgroup, and the number of positive roots strictly decreases.
-/

namespace CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {m n : ℕ} {S : Finset (Lattice m)} {T C : Finset (Lattice n)}
    {y : Lattice m → Lattice m} {z : Lattice n → Lattice n}
    {f : Lattice m →ₗ[ℤ] Lattice n}

structure Restriction (y : Lattice m → Lattice m) (z : Lattice n → Lattice n)
    (S : Finset (Lattice m)) (T : Finset (Lattice n)) (f : Lattice m →ₗ[ℤ] Lattice n) : Prop where
  image : S.image f = T
  inj : Set.InjOn f (S : Set (Lattice m))
  pair : ∀ a ∈ S, ∀ b ∈ S, Lattice.pair (f a) (z (f b)) = Lattice.pair a (y b)

namespace Restriction
variable (h : Restriction y z S T f)
include h

theorem card : S.card = T.card := by
  rw [← h.image,Finset.card_image_iff.mpr h.inj]

theorem mem {a : Lattice m} (ha : a ∈ S) : f a ∈ T :=
  h.image ▸ (Finset.mem_image.mpr ⟨a,ha,rfl⟩ : f a ∈ S.image f)

theorem highest {a : Lattice m} (ha : a ∈ S) (he : Highest T (f a)) : Highest S a := by
  refine ⟨ha,fun b hb hi => h.inj hb ha (he.2 _ (h.mem hb) ?_)⟩
  rw [← map_sub]
  exact AddSubmonoid.closure_le.mpr (show (S : Set (Lattice m)) ⊆
    (AddSubmonoid.closure (T : Set (Lattice n))).comap f.toAddMonoidHom from
    fun _ hs => AddSubmonoid.subset_closure (h.mem hs)) hi

theorem perp {a : Lattice m} (ha : a ∈ S) :
    Restriction y z (S.filter (fun b => Lattice.pair b (y a) = 0))
      (T.filter (fun b => Lattice.pair b (z (f a)) = 0)) f := by
  refine ⟨?_,h.inj.mono (Finset.filter_subset _ _),fun b hb c hc =>
    h.pair _ (Finset.mem_filter.mp hb).1 _ (Finset.mem_filter.mp hc).1⟩
  ext b
  rw [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hc
    exact ⟨h.mem hc,(h.pair _ hc _ ha).trans hp⟩
  rintro ⟨hb,hp⟩
  rw [← h.image] at hb
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨c,Finset.mem_filter.mpr ⟨hc,(h.pair _ hc _ ha).symm.trans hp⟩,rfl⟩

theorem cascade (c : Cascade z T C) :
    ∃ D, Cascade y S D ∧ D.image f = C ∧ D.card = C.card := by
  induction c generalizing S with
  | empty =>
    have he : S = ∅ := Finset.card_eq_zero.mp h.card
    subst S
    exact ⟨∅,.empty,Finset.image_empty _,rfl⟩
  | @step T C a high tail ih =>
    have ha := high.1
    rw [← h.image] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D,hd,he,_⟩ := ih (h.perp hb)
    have ht := Cascade.step (h.highest hb high) hd
    have hm : (insert b D).image f = insert (f b) C := by rw [Finset.image_insert,he]
    exact ⟨_,ht,hm,by rw [← hm,Finset.card_image_iff.mpr (h.inj.mono ht.subset)]⟩

end Restriction
end
end CharTwo.Lattice

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {H : AffineGroup K B} {E : H.Flag} {e : E.Data} {q : e.RootGroups}
    {a : F.P} {f : F.P →ₗ[ℤ] E.P}

abbrev PerpRestriction (d : F.Data) (e : E.Data) (a : F.P) (f : F.P →ₗ[ℤ] E.P) :=
  Restriction d.coroot e.coroot (d.perp d.roots a) e.roots f

namespace DominantRoot
variable (g : d.DominantRoot a) (hr : d.PerpRestriction e a f)
include g hr

theorem lowerN : e.N < d.N := by
  rw [N,N,← hr.card]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun hs => ?_⟩
  have h := (Finset.mem_filter.mp (hs g.root)).2
  rw [g.two] at h
  contradiction

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]

theorem lowerD (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (he : e.cascade.card = e.r) : d.lowerD a = e.D := by
  obtain ⟨C,hc,_,hm⟩ := hr.cascade e.recursion
  rw [h.lowerD_eq ht g hc,hr.card,hm,he]
  rfl

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
