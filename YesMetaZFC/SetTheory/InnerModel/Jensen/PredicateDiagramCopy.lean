import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramAssignment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLowValues

/-! # 由关系表和低值图同时实现二根

共用域 T 上只查询低值图。反射句中不出现高层 X 和实际求值图 f。
上方核验时可用更大的值界 W，故无需假定壳图在共同后继处连续。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (l : M.Models KP) in
set_predicate Rdg_copy_d / rdg_copy_m (ω U Q E D B R S T W j s) in M using l,l.1 :=
  ⟪Rdg_cards_d(U,E) ∧ Rdg_assign_d(ω,U,Q,E,D,B,R,s) ∧
    ∀ x ∈ T, ∃ a ∈ D, ∃ y ∈ W, rd_entry0_sat_l(x,a,s) ∧ rd_entry0_sat_l(a,y,S) ∧ rd_entry0_sat_l(x,y,j)⟫

theoremₛ rdg_copy_delta_l {l} (ω U Q E D B R S T W j s : Term l) :
    (rdg_copy_m ω U Q E D B R S T W j s).IsDelta0 :=
  .conj (rdg_cards_delta_l ..) (.conj (rdg_assign_delta_l ..)
    (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

structure Rdg_data_d (ω V X A D B R S f : M.Domain) : Prop where
  table : ∃ C, Ra_card_set_d X C ∧ Rdg_table_d ω D B R X f A C
  low : Rdg_low_d D V f S

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (data : Rdg_data_d ω V X A D B R S f)
include Z hw data

theoremₛ Rdg_copy_d.evaluate_l (ok : Rdg_copy_d ω U Q E D B R S T W j s) :
    ∃ g, Cp0_d U D X s f g ∧ Ra_fin_map_d k U Q X A g ∧ Ra_cards_d U X g ∧
      ∀ x, M.mem x T → ∃ y, M.mem y V ∧ Rd_entry_d x y j ∧ Rd_entry_d x y g := by
  obtain_dep ⟨C,cards,tab⟩ := data.table
  obtain_dep ⟨g,c,fin,keep⟩ := ok.2.1.evaluate_l Z hw tab cards (rdg_cards_iff_l.mp ok.1)
  refine ⟨g,c,fin,keep,fun x xt => ?_⟩
  obtain_dep ⟨a,_,y,_,xa,ay,xy⟩ := ok.2.2 x xt
  obtain ⟨fy,yv⟩ := (data.low.entry_l tab.1).mp ay
  exact ⟨y,yv,xy,(c.value_l ok.2.1.1 tab.1 xa).mpr fy⟩

theoremₛ Rdg_data_d.copy_l (dc : Dc_d I ω) (small : M.CardinalLessOrEqual I U ω)
    (fin : Ra_fin_map_d k U Q X A g) (keep : Ra_cards_d U X g)
    (cover : ∀ x y, Rd_entry_d x y g → ∃ a, Rd_entry_d a y f)
    (vw : M.MemberSubset V W)
    (common : ∀ x, M.mem x T → ∃ y, M.mem y V ∧ Rd_entry_d x y j ∧ Rd_entry_d x y g) :
    ∃ E s, Rdg_copy_d ω U Q E D B R S T W j s ∧ Cp0_d U D X s f g := by
  obtain_dep ⟨C,cards,tab⟩ := data.table
  obtain_dep ⟨E,eu⟩ := ra_card_set_l Z U
  obtain_dep ⟨s,assign,c⟩ := tab.labels_l Z hw cards eu dc small fin keep cover
  refine ⟨E,s,⟨rdg_cards_iff_l.mpr eu,assign,fun x xt => ?_⟩,c⟩
  obtain_dep ⟨y,yv,xy,xg⟩ := common x xt
  obtain_dep ⟨a,xa,ay⟩ := (c.entry_l assign.1 tab.1).mp xg
  exact ⟨a,(assign.1.bound_l xa).2,y,vw y yv,xa,(data.low.entry_l tab.1).mpr ⟨ay,yv⟩,xy⟩

end YesMetaZFC.SetTheory.InnerModel
