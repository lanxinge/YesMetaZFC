import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageEquivalence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageNegative

/-! # 像表中的真条目构成初段
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r δ A V n z t h : M.Domain}
variable {H F p u v w β E B J L Q s T U W G W' a' ρ τ ν θ : M.Domain}
variable {p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
    (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (tab : Rth_positive_d k ω b Y E ν a' p' T)
include dst keep img hx gen aa pp tab

/-- 任意真条目都严格早于任意假条目。先固定真条目的共同成功界，
再对假条目在这一个阶段的判定取补。 -/
theoremₛ Eu_action_d.before_l (ry : Rd_entry_d r y J) (sz : Rd_entry_d s z J)
    (yes : M.mem y T) (no : ¬ M.mem z T) :
    Ew_big_d ω d L F fun e => ∀ u v, Ew_value_d d L r e u → Ew_value_d d L s e v →
      Rst_before_d k ω X A ρ (Rp_value_d k act.quot.source.model kind h)
        (Rst_ask_d k ω c X a p) u v := by
  have uq := act.quot
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  have left := act.stage_entry_l Z top dst keep img hx gen aa pp tab ry
  have right := act.stage_entry_l Z top dst keep img hx gen aa pp tab sz
  haveₛ⟨δ,dr,early⟩ := left.mp yes
  have name := rp_value_l Z uq.source.model (ja_value_trans_l K lx) kind hx
  have test := rst_ask_l Z hw oa lx uq.source.model uq.source.amenable
    (fn.input_mem_of_pairMember aa) (fn.input_mem_of_pairMember pp)
  have late := (act.stage_decide_l Z top name test dr sz).resolve_left
    (fun hit => no (right.mpr ⟨δ,dr,hit⟩))
  exact (early.and_l Z uq.measures hw late).mono_l fun _ _ ok u v ru sv =>
    ⟨δ,dr,ok.1 u ru,ok.2 v sv⟩

omit hx gen in
/-- 真条目总落在原表的像中。这个方向只反射实际的低级见证，
无须为整个源层预设任何生成性。 -/
theoremₛ Eu_action_d.entry_in_l (src : Rth_positive_d k ω c X A ρ a p W)
    (cover : M.MemberSubset W V) (ww : Rd_entry_d V W' j) (ry : Rd_entry_d r y J) (yes : M.mem y T) : M.mem y W' := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have low : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have vy : M.MemberSubset ν Y := by
    intro i iv
    haveₛ⟨_,_,_,du,iu⟩ := (img _).mp iv
    exact uq.collapse.transitive _ (fn.output_mem_of_pairMember du) _ iu
  have cy := (uq.level_l Z).2.1
  haveₛ⟨t,input,hit⟩ := (tab.ask_l Z cy vy (fn.output_mem_of_pairMember pp)).mp yes
  haveₛ⟨s,_,st⟩ := uq.collapse.onto _ (input.mem_l Z cy vy)
  haveₛ⟨δ,dr,below⟩ := (act.sup_input_l Z top keep img dst st).mp input
  let ps : Fin 2 → M.Domain := fun i => [s,r].get i
  let v : Fin 2 → M.Domain := fun i => [t,y].get i
  have val : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have both := below.and_l Z uq.measures hw ((act.ask_l Z aa pp val).mp hit)
  have node := (uq.raw.node _).mp (uq.collapse.function.bound_l st).1
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have ot := (top.height.nonempty_limit_l Z oa lx (fn.input_mem_of_pairMember aa)).1
  have ord := top.layer.theory.unfold_l.2.1.ordinal_l ot
  refine (act.member_l Z ww ry).mpr (both.mono_l fun e fe ok x rx => ?_)
  haveₛ⟨w,_,sw,_⟩ := node.value_l k fe
  haveₛ⟨i,id',rest⟩ := ok.1 _ sw
  exact cover _ <| (src.ask_l Z uq.source.amenable.1 low (fn.input_mem_of_pairMember pp)).mpr
    ⟨w,⟨i,ord.transitive _ dr _ id',rest⟩,ok.2 (fun j => [w,x].get j) (by rowₛ)⟩

end YesMetaZFC.SetTheory.LargeCardinal
