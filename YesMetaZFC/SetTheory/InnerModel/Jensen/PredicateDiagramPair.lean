import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramCopy

/-! # 共同低层中的两张表

只对载体的实际求值图取像。低表在同一组旧参数上前送，
得到的判断覆盖新标签，而不局限于旧标签的逐点像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
section
variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include Z hw ld lb lv ht db num cut

theoremₛ Ra_power_cut_d.diagram_l (acc : Ra_acceptable_d k A β)
    (wv : M.mem ω V) (dv : M.mem D V) (fx : M.mem f X) (fn : Fn0_d D X f) :
    ∃ B R S, M.mem B V ∧ M.mem R V ∧ M.mem S V ∧ Rdg_data_d ω V X A D B R S f := by
  obtain_dep ⟨C,cards⟩ := ra_card_set_l Z X
  have cl := cards.closed_l Z hw cut.ordinal cut.level acc
  have agree := cut.agree_l Z hw lb lv ht db num
  obtain_dep ⟨B,R,bv,rv,table⟩ := rdg_low_table_l Z cut.ordinal cut.level (ja_value_closed_l K lb.1 lv).1
    agree cl wv dv fx fn
  obtain_dep ⟨S,sv,low⟩ := cut.low_values_l Z hw ld lb lv ht db num dv fx fn
  exact ⟨B,R,S,bv,rv,sv,⟨C,cards,table⟩,low⟩

end

theoremₛ Rdg_data_d.image_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (ty : M.TransitiveSet Y) (map : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y P j)
    (co : Ra_cofinal_d Y j) (ends : (V = X ∧ W = Y) ∨ Rd_entry_d V W j)
    (wx : M.mem ω X) (dd : Rd_entry_d D D' j) (bb : Rd_entry_d B B' j)
    (rr : Rd_entry_d R R' j) (ss : Rd_entry_d S T j) (fg : Rd_entry_d f g j)
    (data : Rdg_data_d ω V X A D B R S f) : Rdg_data_d ω W Y P D' B' R' T g := by
  obtain_dep ⟨C,cards,tab⟩ := data.table
  obtain_dep ⟨E,next⟩ := ra_card_set_l Z Y
  have marks := map.card_set_l Z hw oa lx acc cards ty co next
  have table := tab.image_l Z hw oa lx ty map fin (cards.closed_l Z hw oa lx acc) marks dd bb rr fg wx
  exact ⟨⟨E,next,table⟩,data.low.image_l Z map ends dd fg ss tab.1 table.1⟩

end YesMetaZFC.SetTheory.InnerModel
