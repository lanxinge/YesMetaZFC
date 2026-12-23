import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.HigherWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformFixedNames

/-! # 为每个高次代表选取低级有限支持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d g P i x y b r A V n h H D F q : M.Domain}
variable {p v w m B J L Q U W G ρ σ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq

/-- 高次代表的值随支撑改变。在每一点取低级单值名字，选值后得到
商内一份有限支持的代表。紧邻作用次数时，原生成性本身提供选表用的低名。 -/
theoremₛ Eu_quot_d.label_l (layer : Rg_level_d k ω c X θ n A ρ)
    (nm : M.MemberSubset n m) {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ A g)
    (px : M.mem p X) (gen : Rp_gen_d ω ρ uq.source.model g p) (ry : Rd_entry_d r y J) :
    ∃ q W, Rd_entry_d q W J ∧ Ew_big_d ω d L F fun e =>
      ∀ V x, Ew_value_d d L q e V → Ew_value_d d L r e x →
        Rp_denotes_d k ω ρ uq.source.model g p V x := by
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨_,_,_,lb,lv,height,sub⟩ := layer.initial
  have low : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have lim := height.nonempty_limit_l Z lb.1 lv ((height _).mp layer.wide).1
  have access : Eu_access_d k ω θ m D σ uq.source.model n := by
    have om := hw.members_areOrdinals k m stage.layer.theory.unfold_l.1
    rcases KP.ordinal_trichotomy_l k (hw.members_areOrdinals k n layer.theory.unfold_l.1) om
      with eq | lt | gt
    · subst n
      have ot := (ht.nonempty_limit_l Z oa lx px).1
      obtain ⟨rfl,rfl⟩ := layer.theory.unique_l Z hw ot stage.layer.theory
      exact .inr ⟨rfl,uq.terms_l Z prior px (fun w hit =>
        gen w (hit.mem_l Z uq.source.amenable.1 low))⟩
    · exact .inl lt
    exact (KP.mem_irrefl_d k m (nm _ gt)).elim
  let Φ := fun v : Fin 2 → M.Domain => Rp_denotes_d k ω ρ uq.source.model g p (v 0) (v 1)
  have test := prior.label_l Z hw oa lx ht uq.source.model uq.source.amenable layer px
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l ry).1
  have all : Eu_true_d ω d L F (l := 1) (fun _ => r)
      (fun v => ∃ V, M.mem V X ∧ Φ (Fin.cases V v)) := by
    refine uq.measures.all_l Z hw fun e fe v eval => ?_
    haveₛ⟨x,xx,_,eq⟩ := node.value_l k fe
    have vx : M.mem (v 0) X := eq _ (eval 0) ▸ xx
    exact (gen _ vx).uniform_l Z hw oa lx uq.source.model uq.source.amenable lim low
  haveₛ⟨q,W,qw,hit⟩ := uq.choose_value_l Z layer.theory access
    (ps := fun _ : Fin 1 => r) (v := fun _ => y) (fun _ => ry) test all
  refine ⟨q,W,qw,Ew_big_d.mono_l hit fun e fe good V x qv rx => ?_⟩
  exact good (fun i => [V,x].get i) (by rowₛ)

end YesMetaZFC.SetTheory.LargeCardinal
