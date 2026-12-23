import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LengthOrder
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 不动行长的内部基数性随树图传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j f g i a b r V h u α L T U W G W' U' : M.Domain}
variable {ρ O : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 用过渡图一次搬运“任意 f 都不能把 L 压到某一更小序数”。
不要求整棵树的行长已保序，也不要求两个端点给出同一层级。 -/
theoremₛ Itc_card_d.fixed_l (card : Itc_card_d O i L)
    (edge : It_map_d G i j h) (fixed : Rd_entry_d L L h) : Itc_card_d O j L := by
  have graph := tree.diagram
  haveₛ⟨ia,_⟩ := graph.order.bound _ _ (graph.map_bound_l Z edge)
  haveₛ⟨b,ib⟩ := (graph.model_domain _).mp ia
  haveₛ⟨V,S,mv,tv⟩ := models _ _ ib
  have cl := card b V S ib mv.1.1
  intro e W U je key
  haveₛ⟨W',U',mw,tw⟩ := models _ _ je
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M mw.1.1 key
  have map := graph.elementary _ _ _ _ _ _ _ _ _ edge ib je mv.1 mw.1
  let φ := set! (f a) ⟪∀ u ∈ a, ¬ ⌜co_inj0_m⌝ₚ(a,u,f)⟫
  let ρ := envₛ[L]
  have read f : Formula.satisfies (ρ.push f) φ ↔ ∀ u, M.mem u L → ¬ Co_inj0_d L u f := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,co_inj0_sat_l Z.1]
    rfl
  have all := map.forall_delta_l Z tree.omega tv tw mv mw φ (by closedₛ)
    (.forallMem _ (.neg (co_inj0_delta_l ..))) ρ ρ (fun _ => fixed)
  refine ⟨map.1.1.output_mem_of_pairMember fixed,cl.2.1,?_⟩
  rintro u ul ⟨f,fw,inj⟩
  exact (read _).mp (all.mp (fun g gv => (read g).mpr
    (fun r rl small => cl.2.2 r rl ⟨g,gv,small⟩)) f fw) u ul inj

end YesMetaZFC.SetTheory.LargeCardinal
