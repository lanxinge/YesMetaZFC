import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DefinableRelations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeInitialImage

/-! # 正次数作用保留构造谓词的截面
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b A V n t h H F q : M.Domain}
variable {p u v w α β B J L Q U G a' K t' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 对角图同时保持构造谓词的全部截面。目标构造层取相应谓词的正条件迹，
不要求它等于目标用于查询的混合谓词。 -/
theoremₛ Eu_action_d.construct_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d act.quot.source.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))) :
    ∃ V β, M.IsOrdinal β ∧ InnerModel.Ja_value_d V β Y ∧ Ra_fin_map_d k X A Y V j ∧
      Rs_def_d act.quot.target (n := 2) (fun v => Ra_cut_d V (v 0) (v 1)) := by
  have uq := act.quot
  haveₛ⟨V,marks,_,β,ob,ly⟩ := uq.level_of_l Z oa lx old
  have fin := (act.elementary.s0_l I).fin_map_l k uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive
  refine ⟨V,β,ob,ly,⟨fin.inject,fin.member,fin.transitive,?_,fin.rud⟩,?_⟩
  case refine_2 =>
    -- 先将定义截面的公式送到目标，再用截面的唯一性反读。
    let swap : Fin 2 → Fin 2 := Fin.cases (1 : Fin 2) (fun _ : Fin 1 => (0 : Fin 2))
    haveₛ⟨ψ,test,read⟩ := act.sigma_l Z (old.reindex_l swap)
    refine (test.reindex_l swap).congr_l fun v inside => ?_
    haveₛ⟨p,_,px⟩ := uq.collapse.onto _ (inside 0)
    have law {q y} (qy : Rd_entry_d q y J) :=
      read (ps := Fin.cases q (fun _ => p)) (v := Fin.cases y (fun _ => v 0)) (Fin.cases qy (fun _ => px))
    have eq : (fun i => v (swap i)) = (Fin.cases (v 1) (fun _ : Fin 1 => v 0)) := by rowₛ
    rw [eq]
    constructor
    · intro h
      haveₛ⟨q,_,qy⟩ := uq.collapse.onto _ (inside 1)
      exact uq.cut_l Z marks px qy ((law qy).mp h)
    intro cut
    haveₛ⟨q,y,qy,part,hit⟩ := uq.cut_name_l Z marks old (ja_value_closed_l K oa lx) px
    exact (law (ra_cut_unique_l Z.1 part cut ▸ qy : Rd_entry_d q (v 1) J)).mpr hit
  intro a t u v au tv cap
  haveₛ⟨p,pu,cp⟩ := act.diagonal au
  haveₛ⟨q,qv,cq⟩ := act.diagonal tv
  have node {p x} (px : Rd_entry_d p x J) := (uq.raw.node _).mp (uq.collapse.function.bound_l px).1
  refine uq.cut_l Z marks pu qv (uq.measures.all_l Z uq.source.omega fun e fe w eval => ?_)
  have a' : w 1 = a := (node pu).unique_l k fe (eval 1) (cp e fe)
  have t' : w 0 = t := (node qv).unique_l k fe (eval 0) (cq e fe)
  change Ra_cut_d A (w 1) (w 0)
  rwa [a',t']

end YesMetaZFC.SetTheory.LargeCardinal
