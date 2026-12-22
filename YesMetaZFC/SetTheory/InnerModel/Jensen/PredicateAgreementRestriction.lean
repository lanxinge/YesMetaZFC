import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 有界图的限制认出相同的起始层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_fin_map_d.predicate_l (cl : Ra_closed_d A X)
    (fin : Ra_fin_map_d k X A Y B j) (xy : Rd_entry_d x y j) : M.mem x A ↔ M.mem y B := by
  have xx := fin.inject.1.input_mem_of_pairMember xy
  obtain_dep ⟨D,dx,one⟩ := cl.1.exists_l k .pair xx xx xx
  obtain_dep ⟨E,_,de⟩ := fin.inject.1.2.2 D dx
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A D
  obtain_dep ⟨Q,_,pq⟩ := fin.inject.1.2.2 P (cl.2 _ dx _ cut)
  have new := fin.cut de pq cut
  have xd := (one x).mpr (.inl rfl)
  exact ⟨fun h => (new.1 _ ((fin.member xy pq).mp (cut.2 _ xd h))).2,
    fun h => (cut.1 _ ((fin.member xy pq).mpr (new.2 _ ((fin.member xy de).mp xd) h))).2⟩

theoremₛ Ra_agree_d.restriction_l (ob : M.IsOrdinal b) (lv : Ja_value_d P b V)
    (lx : Ra_level_d A X) (agree : Ra_agree_d d V X)
    (low : Ra_fin_map_d k V P W B g) (fin : Ra_fin_map_d k X A Y B j)
    (res : M.IsRestrictionOf I g j V) :
    (∀ x, M.mem x V → (M.mem x P ↔ M.mem x A)) ∧ Ja_value_d A b V ∧
      ∃ α, Ra_power_cut_d A b V d α X := by
  have same x (xv : M.mem x V) : M.mem x P ↔ M.mem x A := by
    obtain_dep ⟨y,_,xy⟩ := low.inject.1.2.2 x xv
    exact (low.predicate_l Z (ja_value_closed_l K ob lv) xy).trans
      (fin.predicate_l Z (lx.closed_l K) ((res.2 x y).mp xy).2).symm
  have old := ja_value_congr_l K ob lv same
  obtain_dep ⟨a,oa,la⟩ := lx
  refine ⟨same,old,a,oa,?_,la,agree.power⟩
  rcases KP.ordinal_trichotomy_l k ob oa with rfl | ba | ab
  · exact fun _ h => h
  · exact oa.transitive _ ba
  · exact (KP.mem_irrefl_d k X (agree.sub _ (ja_value_mem_l K ab la old))).elim

end YesMetaZFC.SetTheory.InnerModel
