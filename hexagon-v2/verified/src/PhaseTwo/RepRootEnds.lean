import PhaseTwo.RepRootDerivative

/-!
# The endpoint parameters for all central choices of the root datum
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root


structure RootEnds where
  params : Submodule K K
  bot : params →ₗ[K] K
  top : params →ₗ[K] K
  kills : ∀ t, top t • Hₐ = 0
  independent : ∀ t x, x ∈ d.flatSpace a →
    bot t • Fₐ + top t • Eₐ + Sh x ∈ (Tₐ).image → t = 0
  span : ∀ M : Submodule K G.lie, (Tₐ).image ≤ M →
    (∀ x ∈ d.flatSpace a, Sh x ∈ M) →
    (∀ t, bot t • Fₐ + top t • Eₐ ∈ M) → (Tₐ).kernel ≤ M

include ht

def ends_even (e : a = b+b) : RootEnds g h where
  params := ⊤
  bot := (⊤ : Submodule K K).subtype
  top := 0
  kills _ := zero_smul _ _
  independent t x hx he := by
    change t.val • Fₐ + (0:K) • Eₐ + Sh x ∈ (Tₐ).image at he
    rw [zero_smul,add_zero] at he
    exact Subtype.ext ((g.even_line h ht e).independent _ _ hx he)
  span M hi hf hl := by
    have hm := hl ⟨1,Submodule.mem_top⟩
    change (1:K) • Fₐ + (0:K) • Eₐ ∈ M at hm
    rw [one_smul,zero_smul,add_zero] at hm
    exact (g.even_line h ht e).span _ hi hf hm

def ends_absent {v : F.Y} (hv : Lattice.pair a v = 1) (he : Hₐ = 0) : RootEnds g h where
  params := ⊤
  bot := 0
  top := (⊤ : Submodule K K).subtype
  kills _ := by rw [he,smul_zero]
  independent t x hx hm := by
    change (0:K) • Fₐ + t.val • Eₐ + Sh x ∈ (Tₐ).image at hm
    rw [zero_smul,zero_add] at hm
    exact Subtype.ext ((g.absent_line h ht hv he).independent _ _ hx hm)
  span M hi hf hl := by
    have hm := hl ⟨1,Submodule.mem_top⟩
    change (0:K) • Fₐ + (1:K) • Eₐ ∈ M at hm
    rw [zero_smul,one_smul,zero_add] at hm
    exact (g.absent_line h ht hv he).span _ hi hf hm

def ends_plain {v : F.Y} (hv : Lattice.pair a v = 1) (he : Hₐ ≠ 0) : RootEnds g h where
  params := ⊥
  bot := 0
  top := 0
  kills _ := zero_smul _ _
  independent t _ _ _ := Subtype.ext t.property
  span _ hi hf _ := g.centralizer_span h ht hi hf (hi (g.primitive_vector p hv))
    (fun e => (he e).elim)

theorem root_ends : Nonempty (RootEnds g h) := by
  rcases g.dichotomy with ⟨b,hb⟩|⟨v,hv⟩
  · exact ⟨ends_even g h ht hb⟩
  by_cases he : Hₐ = 0
  · exact ⟨ends_absent g h ht hv he⟩
  exact ⟨ends_plain g h ht hv he⟩


end PhaseTwo.Rep
