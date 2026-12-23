import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.HigherRelations
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.NamedRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UniversalRelation

/-! # 由源生成关系命名高次商
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y b r V n z H D F p u v : M.Domain}
variable {w β m u' E B J L Q s T U G σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 源的原次数生成关系与代表图求值合并，给出目标的同次数生成关系。
码的域只需容纳源低码的像和有限支撑。 -/
theoremₛ Eu_action_d.generate_l (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
    (tx : M.MemberSubset T X) (span : Ru_span_d act.quot.source.model (.step θ m D σ) T)
    (cv : Rd_closed_d V) (vy : M.MemberSubset V Y) (wv : M.MemberSubset ω V) (lv : M.MemberSubset L V)
    (image : ∀ u z, M.mem u T → Rd_entry_d u z j → M.mem z V) :
    Ru_span_d act.quot.target (.step β m E ν) V := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨height,stage⟩ := uq.source.ready
  haveₛ⟨Φ,test,all⟩ := span
  have trial := rg_apply_l Z uq.source.omega oa lx uq.source.model uq.source.amenable
    height stage.layer (Φ := Φ) test
  haveₛ⟨Ψ,def',move⟩ := act.relation_l Z ht dst named trial
  let eval := fun w x => Ψ (fun i : Fin 2 => [w,x].get i)
  have eq (v : Fin 2 → M.Domain) : (fun i : Fin 2 => [v 0,v 1].get i) = v := by rowₛ
  have code : Rg_def_d uq.target E ν (n := 2) (fun v => eval (v 0) (v 1)) :=
    def'.congr_l fun v _ => iff_of_eq (congrArg Ψ (eq v).symm)
  have law : Eu_relation_d ω d L F J (l := 2)
      (fun v => Rg_apply_d uq.source.model D σ Φ (v 0) (v 1)) (fun v => eval (v 0) (v 1)) := by
    intro ps v vals
    exact (iff_of_eq (congrArg Ψ (eq v))).trans (move vals)
  refine ⟨eval,code,fun y yy => ?_⟩
  haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ yy
  have names s (sx : M.mem s X) : ∃ u u', M.mem u X ∧ Rd_entry_d u u' j ∧ M.mem u' V ∧
      ∀ z, M.mem z X → (Φ u z ↔ z = s) := by
    haveₛ⟨u,ut,one⟩ := all _ sx
    haveₛ⟨u',_,uu⟩ := act.elementary.inject.1.2.2 _ (tx _ ut)
    exact ⟨u,u',tx _ ut,uu,image _ _ ut uu,one⟩
  haveₛ⟨w,p,wv',pw,run⟩ := act.program_name_l Z cv vy wv lv (Φ := Φ) names ry
  exact ⟨w,wv',fun _ zy => Eu_relation_d.unique_l Z uq (Φ := Rg_apply_d uq.source.model D σ Φ)
    (Ψ := eval) law pw ry run zy⟩

end YesMetaZFC.SetTheory.LargeCardinal
