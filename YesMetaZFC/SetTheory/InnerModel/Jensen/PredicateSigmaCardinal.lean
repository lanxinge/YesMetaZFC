import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalSquare
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # Σ₁ 初等图保持内基数

坍缩单射本身是唯一需要无界存在量化的见证，较小序数可由原序数作界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只需从像反射带一个参数的有界见证。 -/
theoremₛ Ra_delta_map_d.cards_of_reflection_l (map : Ra_delta_map_d k X Y j)
    (pull : ∀ (φ : Delta0UnarySchema 1) (ρ η : Env M 1),
      (∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) →
      (∃ y, M.mem y Y ∧ φ.denote η y) → ∃ x, M.mem x X ∧ φ.denote ρ x) :
    Ra_cards_d X Y j := by
  intro a b ab card
  have ob : M.IsOrdinal b := by
    transferₛ from card.2.1 via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  refine ⟨map.inject.1.output_mem_of_pairMember ab,ob,?_⟩
  rintro i ib ⟨f,fy,inj⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ set! (f X) ⟪∃ W ∈ X, ⌜co_inj0_m⌝ₚ(X, W, f)⟫
    delta0 := deltaₛ .existsMem _ (co_inj0_delta_l ..) }
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have sat a f : φ.denote (ρ a) f ↔ ∃ i, M.mem i a ∧ Co_inj0_d a i f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,co_inj0_sat_l Z.1]
    rfl
  haveₛ⟨g,gx,read⟩ := pull φ (ρ a) (ρ b) (fun _ => ab) ⟨f,fy,(sat ..).mpr ⟨i,ib,inj⟩⟩
  haveₛ⟨u,ua,drop⟩ := (sat ..).mp read
  exact card.2.2 u ua ⟨g,gx,drop⟩

theoremₛ Spred_s1_emb_d.cards_l (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (emb : Spred_s1_emb_d I X A Y B j) : Ra_cards_d X Y j :=
  (emb.bounded_l k tx ty).cards_of_reflection_l Z fun φ ρ η image =>
    (emb.exists_l k tx ty φ ρ η image).mpr

end YesMetaZFC.SetTheory.InnerModel
