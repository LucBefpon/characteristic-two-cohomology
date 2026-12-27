import CharTwo.SymbolIndexChoices
import CharTwo.LocalFlagChoice

/-!
# The Borel subgroups and their unipotent radicals

The height cocharacter cuts out the given Borel pair. This identifies
the two pointwise definitions of unipotence with closed connected
normal subgroups, and determines the opposite Borel uniquely from the
torus and positive Borel.
-/

namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag}

namespace Flag

theorem Contracts.rising {η : F.Y} {x : G.Point K} (h : F.Contracts η x) :
    x ∈ F.T.rising η := by
  intro a
  obtain ⟨p,hp,he⟩ := h a
  exact ⟨p,hp,fun z => by rw [F.T.flow_eq,he]⟩

theorem ContractedSet.together_le {η : F.Y} {S : Set (G.Point K)}
    (h : F.ContractedSet η S) : h.together ≤ F.T.half η := by
  rintro _ ⟨t,ht,x,hx,rfl⟩
  exact F.T.half_mem.mpr ⟨t,ht,x,(h.contracted hx).rising,rfl⟩

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (d : F.Data) (red : G.Reductive)

namespace Data
include red

theorem halves : F.plus = F.T.half d.twiceRho ∧ F.minus = F.T.half (-d.twiceRho) := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have h : p.RootSpaces := rank.spaces hr
  let q : d.RootFrame := ⟨p.root,h.support,h.plus⟩
  have hup := (q.upper_generated rank.central).trans q.upperContracts.together_le
  have hlo := (q.lower_generated rank.central).trans q.lowerContracts.together_le
  exact ⟨(F.positive.2 _ (F.T.half_solvable _) hup).symm,
    (F.negative.2 _ (F.T.half_solvable _) hlo).symm⟩

theorem radicals : F.U = (F.T.rising d.twiceRho : Set (G.Point K)) ∧
    F.Uminus = (F.T.rising (-d.twiceRho) : Set (G.Point K)) := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  have h := (rank.rootGroups hr).contracts rank.support.positive
  constructor
  · exact Set.ext fun x => ⟨fun hx => (h.upper x hx).rising,fun hx =>
      ⟨by rw [(d.halves red).1]; exact F.T.rising_half _ hx,F.T.rising_unipotent hx⟩⟩
  · exact Set.ext fun x => ⟨fun hx => (h.lower x hx).rising,fun hx =>
      ⟨by rw [(d.halves red).2]; exact F.T.rising_half _ hx,F.T.rising_unipotent hx⟩⟩

end Data
end Flag

namespace Torus
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    {r : ℕ} (T : G.Torus r) (red : G.Reductive) (ht : T.Maximal)
    {B B₁ B₂ : Subgroup (G.Point K)}
    (hb : G.Borel B) (h₁ : G.Borel B₁) (h₂ : G.Borel B₂)
    (e₁ : B ⊓ B₁ = T.τ.range) (e₂ : B ⊓ B₂ = T.τ.range)

include red ht hb h₁ h₂ e₁ e₂ in
theorem opposite_unique : B₁ = B₂ := by
  let P : G.Flag := ⟨r,T,ht,B,B₁,hb,h₁,e₁⟩
  let Q : G.Flag := ⟨r,T,ht,B,B₂,hb,h₂,e₂⟩
  obtain ⟨d⟩ := P.data_exists red
  obtain ⟨e⟩ := Q.data_exists red
  let f : P.Data := ⟨e.roots,e.positive,e.coroot,e.reflection,d.w₀,d.longest,e.cascade,e.recursion⟩
  have he : d.twiceRho = e.twiceRho := d.twiceRho_eq f
  change P.minus = Q.minus
  rw [(d.halves red).2,(e.halves red).2,he]

include red ht hb in
theorem existsUnique_opposite (htb : T.τ.range ≤ B) :
    ∃! C : Subgroup (G.Point K), G.Borel C ∧ B ⊓ C = T.τ.range := by
  obtain ⟨C,hc,he⟩ := T.opposite_for_borel red ht hb htb
  exact ⟨C,⟨hc,he⟩,fun _ h => T.opposite_unique red ht hb h.1 hc h.2 he⟩

end Torus
end
end CharTwo.AffineGroup
