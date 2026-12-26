import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeData
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerLos
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.GeneratingLevels
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ParameterTerms
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperLimit
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectedNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerDegrees
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftLow

/-! # 实际正次数超幂的迭代条件与低名缺口
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ g P i x y a b r δ A V n z h : M.Domain}
variable {H D F q p u w β η m E B J L Q U G ξ ρ σ τ ν θ : M.Domain}
variable {K C l : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 末行的投射是逐点像的并。用它反射低于投射的判断时，
只需一次更大的源序数及有界初等性。 -/
theoremₛ Eu_action_d.upper_grade_l (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ τ)
    (names : ∀ p q, Rd_entry_d p q j → Rp_row_gen_d k ω θ n ρ act.quot.source.model p →
      Rp_row_gen_d k ω β n τ act.quot.target q) :
    Ild_grade_d k ω n n θ β j act.quot.source.model act.quot.target A ρ E τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,lg,lv,height,sub⟩ := top.layer.initial
  have dr := ((height _).mp top.low).1
  have lim := height.nonempty_limit_l Z lg.1 lv dr
  have ot := (top.height.nonempty_limit_l Z oa lx (sub _ dr)).1
  haveₛ⟨_,_,bound,image⟩ := act.sup_l Z top
  refine ⟨?_,fun {_ _} pr hc {_ _} val => act.sup_block_l Z top dst keep img pr hc val,
    fun h => (KP.mem_irrefl_d k _ h).elim,fun _ => ⟨lim,img,names⟩⟩
  intro a y ay
  refine ⟨⟨fun ar => (img _).mpr ((bound _).mp (image _ _ ar ay)),?_⟩,fun _ _ _ _ pq tv hit =>
    act.table_image_l Z keep ((top.layer.theory.entry_l Z hw ot).mp hit).1 ay pq tv hit⟩
  intro yt
  haveₛ⟨i,ir,z,iz,yz⟩ := (img _).mp yt
  exact lim.1.transitive _ ir _ (((act.elementary.s0_l I).mem_l k uq.source.model uq.target ay iz).mpr yz)
end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 严格低级的存在块初等性、整表传递和缺失反射均由实际的商给出。 -/
theoremₛ Eu_action_d.lower_grade_l (ht : Ra_height_d β Y)
    (su : M.SuccessorOf u m) (lt : M.mem n u)
    (lev : Rth_level_d k ω c X θ n A ρ) (dst : Rth_level_d k ω b Y β n E τ) :
    Ild_grade_d k ω u n θ β j act.quot.source.model act.quot.target A ρ E τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have om := hw.members_areOrdinals k _ uq.source.ready.2.layer.theory.unfold_l.1
  have nm : M.MemberSubset n m := ((su _).mp lt).elim (om.transitive _) (fun h a ha => (h a).mp ha)
  haveₛ⟨_,xx⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  have keep := act.preserve_l Z ht lev nm dst
  have img := act.projection_image_l Z ht lev nm dst keep
  have blocks : Rg_map_d uq.source.model uq.target A ρ E τ j :=
    fun {_ _} pr hc {_ _} val => act.elementary_l Z ht lev dst pr hc nm val
  have fn := act.elementary.inject.1
  refine ⟨?_,blocks,fun _ => ⟨img.value,fun p q V pq hit =>
    (act.at_cut_l Z ht lev nm dst pq).mpr ⟨V,hit⟩⟩,
    fun eq => (KP.mem_irrefl_d k _ (eq ▸ lt : M.mem u u)).elim⟩
  intro a y ay
  refine ⟨?_,fun _ _ _ _ pq tv hit =>
    act.table_image_l Z keep ((lev.entry_l Z hw ot).mp hit).1 ay pq tv hit⟩
  have map := act.elementary.s0_l I
  rcases img.value with cut | ⟨left,right⟩
  · exact map.mem_l k uq.source.model uq.target ay cut
  rw [left a,right y,and_iff_right (fn.input_mem_of_pairMember ay),
    and_iff_right (fn.output_mem_of_pairMember ay)]
  exact map.ordinal_l k uq.source.model uq.target (ja_value_trans_l K lx) uq.collapse.transitive ay

/-- 由实际的低输入名字和投射层生成关系确定原次数，不需要选取零次商。 -/
theoremₛ Eu_action_d.high_degree_l (ht : Ra_height_d β Y) (su : M.SuccessorOf n m)
    (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ))
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
    (span : Eu_span_d k ρ act.quot.source.model (.step θ m D σ)) :
    Ild_degree_d k ω n θ β j act.quot.source.model act.quot.target := by
  have uq := act.quot
  have hw := uq.source.omega
  intro i C ν E τ le lev dst
  rcases le with lt | rfl
  · exact act.lower_grade_l Z ht su lt lev dst
  haveₛ⟨_,_,_,_,oa,lx,old,lg,lt,height,tx,gen⟩ := span
  have ot := (top.height.nonempty_limit_l Z oa lx
    (tx _ ((height _).mp top.layer.wide).1)).1
  obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot top.layer.theory
  have img := act.top_image_l Z su top ht dst named oa lx old lg lt height tx gen
  have keep := act.high_preserve_l Z su top ht dst named
  haveₛ⟨V,ξ,prev,_⟩ := dst.prev_l hw su
  refine act.upper_grade_l Z top dst keep img fun p q pq names => ?_
  have src : Ru_at_d k ω c X θ i (.step θ m D σ) := ⟨rfl,su,uq.source.ready.2.layer.theory⟩
  exact ⟨.step β m V ξ,⟨rfl,su,prev⟩,act.high_names_l Z top ht prev named img pq
    (names.read_l Z hw ot uq.source.model src)⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j .one)
include Z act

/-- 一级没有更低的查询行。若不能得到所需箭头，每个候选生成参数
都漏掉一个一级单值定义无法命名的对象。 -/
theoremₛ Eu_action_d.first_alternative_l :
    ∃ θ n A ρ β, Num_d 0 n ∧ Ru_top_d k ω c X θ d n A ρ .one ∧ Ra_height_d β Y ∧
      (Ild_degree_d k ω n θ β j act.quot.source.model act.quot.target ∨
        ∀ p, M.mem p X → ∃ y, M.mem y X ∧ ¬ Rp_term_d ω ρ act.quot.source.model .one p y) := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨ρ,pr,_⟩ := ra_pr1_exists_l Z hw uq.source.model (ja_value_trans_l K lx)
  haveₛ⟨τ,dst,_⟩ := ra_pr1_exists_l Z hw uq.target uq.collapse.transitive
  haveₛ⟨θ,n,A,zero,top⟩ := act.one_l Z pr
  haveₛ⟨β,_,ht⟩ := KP.ordinal_part_l k uq.collapse.transitive
  refine ⟨θ,n,A,ρ,β,zero,top,ht,?_⟩
  by_cases img : Ra_image_union_d j ρ τ
  case neg =>
    refine .inr fun p px => ?_
    apply Classical.byContradiction
    intro no
    exact img (act.projectum_l Z pr dst px fun y yx =>
      Classical.byContradiction fun bad => no ⟨y,yx,bad⟩)
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have wx := sub _ ((height _).mp top.layer.wide).1
  have ot := (top.height.nonempty_limit_l Z oa lx wx).1
  have ww := (act.bounded_l Z).omega_l k Z hw wx
  haveₛ⟨_,_,_,low,step⟩ := act.bound_l Z pr dst
  have wt := low _ (step _ _ top.layer.wide ww)
  haveₛ⟨_,_,og,ly,_,cut⟩ := act.construct_l Z oa lx old
  left
  intro i C ν E ξ le lev row
  obtain rfl := le.resolve_left (zero _)
  obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot top.layer.theory
  obtain rfl := (row.first_eq_l Z hw og ly uq.target (uq.level_l Z).2 cut dst wt ht zero).symm
  have keep := uq.preserve_zero_l Z ht top.height top.prior.row (row.zero_l zero)
  refine act.upper_grade_l Z top row keep img fun p q pq gen => ?_
  exact ⟨.one,zero,act.first_names_l Z top img pq
    (gen.read_l Z hw ot uq.source.model (g := .one) zero)⟩
end

/-- 在前一行，每个给定参数都遗漏一份低于投射的合法输入。
遗漏的输入 w 可随参数 p 改变，所用语言和行固定。 -/
def Ili_missing_d (l : M.Models KP) (ω θ n : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X B R) : Prop :=
  ∃ m D σ, M.SuccessorOf n m ∧ Rth_level_d l ω c X θ m D σ ∧ M.mem σ θ ∧ M.IsLimitOrdinal σ ∧
    ∃ g, Ru_at_d l ω c X θ m g ∧ Rk_prev_d l ω c X θ D g ∧
      ∀ p, M.mem p X → ∃ w, M.mem w X ∧ Rg_input_d X D σ w ∧ ¬ Rp_term_d ω σ sx g p w

/-- 同一条箭头由该行的实际正次数商给出，使用原临界点、支撑上界和扩张子。 -/
def Ili_action_d (l : M.Models KP) (ω θ n c X B R d L F Y b U S j : M.Domain) : Prop :=
  ∃ H P G Q J, ∃ kind : Ru_kind M, Ru_at_d l ω c X θ n kind ∧
    Eu_action_d l ω c X B R d H P L F G Q Y J b U S j kind

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 取到所需的低级名字，或给出前一行实际漏掉的理论输入。
这一步与本行是否有生成参数无关。 -/
theoremₛ Eu_action_d.low_names_l (hx : Ra_height_d θ X) (tag : Ru_at_d k ω c X θ n kind) :
    Ej_low_d k ω act.quot.source.model kind ∨ Ili_missing_d k ω θ n act.quot.source.model := by
  cases kind with
  | one => exact .inl trivial
  | step η m D σ =>
    obtain ⟨eq,su,prev⟩ := tag
    subst η
    have uq := act.quot
    have hw := uq.source.omega
    by_cases named : Eu_named_d k ω θ D σ uq.source.model
    · exact .inl named
    have st := prev.unfold_l.2.1.1.elim (fun eq => (named (uq.named_l Z (.inl eq))).elim) And.left
    haveₛ⟨_,_,oa,lx,old⟩ := uq.order
    have stage := uq.source.ready.2
    haveₛ⟨g,at',prior⟩ := stage.layer.prev_l Z hw oa lx uq.source.model uq.source.amenable hx old stage.previous
    have lim := (act.lower_limit_l Z prev fun _ h => h).1
    refine .inr ⟨m,D,σ,su,prev,st,lim,g,at',prior,fun p px => ?_⟩
    have ot := (hx.nonempty_limit_l Z oa lx px).1
    refine Classical.byContradiction fun no => named (uq.terms_l Z prior px fun w hit => ?_)
    exact Classical.byContradiction fun bad =>
      no ⟨w,hit.mem_l Z uq.source.amenable.1 (prev.bound_subset_l hx ot),hit,bad⟩

/-- 低表已有名字后，末行若仍不能得到迭代箭头，
每个参数都遗漏一个不能由它和低序数单值定义的元素。 -/
theoremₛ Eu_action_d.grade_l (hy : Ra_height_d β Y) (tag : Ru_at_d k ω c X θ n kind)
    (top : Ru_top_d k ω c X θ d n A ρ kind) (named : Ej_low_d k ω act.quot.source.model kind) :
    Ild_degree_d k ω n θ β j act.quot.source.model act.quot.target ∨
      ∀ p, M.mem p X → ∃ y, M.mem y X ∧ ¬ Rp_term_d ω ρ act.quot.source.model kind p y := by
  have uq := act.quot
  cases kind with
  | one =>
    haveₛ⟨γ,m,C,σ,δ,zero,other,ht,answer⟩ := act.first_alternative_l Z
    obtain rfl := num_unique_l Z.1 (show Num_d 0 n from tag) zero
    obtain rfl := Z.1.eq_of_same_members θ γ fun x => (top.height x).trans (other.height x).symm
    obtain rfl := Z.1.eq_of_same_members β δ fun x => (hy x).trans (ht x).symm
    haveₛ⟨_,_,oa,lx,_⟩ := uq.order
    haveₛ⟨_,xx⟩ := uq.source.model.1.2.1
    have ot := (top.height.nonempty_limit_l Z oa lx xx).1
    obtain ⟨rfl,rfl⟩ := top.layer.theory.unique_l Z uq.source.omega ot other.layer.theory
    exact answer
  | step η m D σ =>
    obtain ⟨eq,su,_⟩ := tag
    subst η
    by_cases span : Eu_span_d k ρ uq.source.model (.step θ m D σ)
    · exact .inl (act.high_degree_l Z hy su top named span)
    refine .inr fun p px => Classical.byContradiction fun no => ?_
    exact span (uq.span_l Z su top (.inr ⟨p,px,fun y yx =>
      Classical.byContradiction fun bad => no ⟨y,yx,bad⟩⟩))

/-- 对齐行号后，若末行已有生成参数，真正的正次数商只可能
在前一行缺少名字。特别是一级商没有这个例外。 -/
theoremₛ Eu_action_d.iteration_l (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (tag : Ru_at_d k ω c X θ n kind) (lev : Rth_level_d k ω c X θ n A ρ)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ n ρ act.quot.source.model p) :
    Ild_degree_d k ω n θ β j act.quot.source.model act.quot.target ∨
      Ili_missing_d k ω θ n act.quot.source.model := by
  rcases act.low_names_l Z hx tag with names | missing
  · have top := act.shift_row_l Z hx tag lev
    haveₛ⟨_,_,oa,lx,_⟩ := act.quot.order
    have ot := (hx.nonempty_limit_l Z oa lx px).1
    refine .inl ((act.grade_l Z hy tag top names).resolve_right fun fail => ?_)
    haveₛ⟨y,yx,no⟩ := fail p px
    exact no (gen.read_l Z act.quot.source.omega ot act.quot.source.model tag y yx)
  exact .inr missing

/-- 若实际作用行是 n 的后继，那么第 n 行的生成参数沿该商取像。
结果还给出下一站第 n 行的极限投射，供内部程序读回。 -/
theoremₛ Eu_action_d.previous_generator_l (hy : Ra_height_d β Y)
    (su : M.SuccessorOf m n) (tag : Ru_at_d k ω c X θ m kind)
    (lev : Rth_level_d k ω c X θ n A ρ) (pq : Rd_entry_d p q j)
    (gen : Rp_row_gen_d k ω θ n ρ act.quot.source.model p) :
    ∃ E τ, Rth_level_d k ω b Y β n E τ ∧ M.IsLimitOrdinal τ ∧
      Rp_row_gen_d k ω β n τ act.quot.target q := by
  cases kind with
  | one =>
    change Num_d 0 m at tag
    exact (tag n su.predecessor_mem).elim
  | step η r D σ =>
    obtain ⟨eq,mr,previous⟩ := tag
    subst η
    have uq := act.quot
    have hw := uq.source.omega
    obtain rfl := su.predecessor_eq Z.1 (hw.members_areOrdinals k _ lev.unfold_l.1) mr
    haveₛ⟨_,_,oa,lx,_⟩ := uq.order
    have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx
      (act.elementary.inject.1.input_mem_of_pairMember pq)).1
    haveₛ⟨γ,ht,all⟩ := act.lower_degrees_l Z
    obtain rfl := Z.1.eq_of_same_members β γ fun i => (hy i).trans (ht i).symm
    haveₛ⟨E,τ,dst,_,_,⟨g,tgt,at',tag',_,_,send⟩,_⟩ := all _ _ _ (fun _ h => h) lev
    have layer := (act.target_layer_l Z hy (fun _ h => h) dst).1
    haveₛ⟨_,_,_,lg,lv,height,_⟩ := layer.initial
    have lim := height.nonempty_limit_l Z lg.1 lv ((height _).mp layer.wide).1
    exact ⟨E,τ,dst,lim,tgt,tag',send p q pq (gen.read_l Z hw ot uq.source.model at')⟩

end YesMetaZFC.SetTheory.LargeCardinal
