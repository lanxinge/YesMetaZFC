import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Overlap
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Return
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CompatibleFork
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RootReturn

/-! # 指定首边和一个参数像的短分支回收

在坍塌内保留前驱和从后继向上的整个树锥。标记取在作用前，
任何共尾的候选枝都必须经过指定边。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d f g P i x y a b r A V n t h H D : M.Domain}
variable {F p u v w α χ E B B' J L Q s T W G N ρ O : M.Domain}

section
structure Itp_after_d (α T i j J : M.Domain) : Prop where
  sub : M.MemberSubset J α
  start : M.mem i J
  between : Itp_between_d T J i
  read : ∀ u, M.mem u J ↔ u = i ∨ Rd_entry_d j u T

private set_predicate Itp_pass_d / itp_pass_m (T i j u) in M using (Extensional M) :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(u,i) ∨ rd_entry0_sat_l(j,u,T)⟫

private theoremₛ itp_pass_delta_l {n} (T i j u : Term n) :
    (itp_pass_m T i j u).IsDelta0 := .disj (.atom ..) (rd_entry0_delta_l ..)

theoremₛ It_pred_d.after_l (k : M.Models KP) (order : It_order_d α T)
    (tn : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N}) (l : (rt_model_l N ne).Models KP)
    (an : M.mem α N) (nt : M.mem T N) (ja : M.mem j α) (pred : It_pred_d T i j) :
    ∃ J, M.mem J N ∧ Itp_after_d α T i j J := by
  have ia := order.ordinal.transitive _ ja _ pred.1
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ set! (u T i j) ⟪⌜itp_pass_m⌝ₚ(T,i,j,u)⟫
    delta0 := deltaₛ itp_pass_delta_l .. }
  let ρ := envₛ[T, i, j]
  have sat u : φ.toUnarySchema.denote ρ u ↔ Itp_pass_d T i j u := readₛ itp_pass_sat_l k.1 ..
  haveₛ⟨J,jn,cut⟩ := rt_delta_sep_l tn ne l φ ρ (by rowₛ [nt,tn _ an _ ia,tn _ an _ ja]) an
  have read u : M.mem u J ↔ u = i ∨ Rd_entry_d j u T := by
    refine (cut u).trans ((and_iff_right_of_imp ?_).trans (sat u))
    intro hu
    rcases (sat u).mp hu with rfl | ju
    · exact ia
    · exact (order.bound _ _ ju).2
  refine ⟨J,jn,fun _ h => ((cut _).mp h).1,(read _).mpr (.inl rfl),?_,read⟩
  intro t u tj iu ut
  apply (read _).mpr
  have antisymm (ui : Rd_entry_d u i T) : u = i := by
    rcases order.forward _ _ ui with eq | lt
    · exact eq
    rcases order.forward _ _ iu with eq | gt
    · exact eq.symm
    · exact (KP.mem_irrefl_d k i ((order.ordinal.mem ia).transitive _ lt _ gt)).elim
  rcases (read _).mp tj with rfl | jt
  · exact .inl (antisymm ut)
  rcases order.chain _ _ _ ut jt with uj | ju
  · rcases (pred.2 _).mp uj with rfl | ui
    · exact .inr uj
    · exact .inl (antisymm ui)
  · exact .inr ju

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

/-- 从施加扩张子之前的节点看，临界点以下的全部坐标在指定尾段固定。 -/
theoremₛ Itp_edge_d.below_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) (tail : Itp_after_d α T i j J) :
    Itp_overlap_d k ω T O G R P ∨
      ∀ ⦃u f⦄, M.mem u J → It_map_d G i u f → ∀ x, M.mem x d → Rd_entry_d x x f := by
  haveₛ⟨χ,supp,_⟩ := step.action.support_l Z tree.omega
  rcases step.stable_l CM tree models supp with bad | stable
  · exact .inl bad
  haveₛ⟨_,crit,_⟩ := step.action.critical
  right
  intro u f uj uf x xd
  rcases (tail.read _).mp uj with rfl | ju
  · exact tree.diagram.identity_at_l Z uf
      ((step.source.domain _).mp (step.action.src.transitive _ crit.source _ xd))
  haveₛ⟨e,ue⟩ := tree.diagram.map_l Z ju
  have xx := stable ue x (supp.ordinal.transitive _ supp.critical _ xd)
  exact tree.diagram.comp _ _ _ _ _ _ step.map ue uf _ _ _ (crit.fixed _ xd) xx

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (tn : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP)
variable (solve : Lr_choices_d N) (al : M.mem α N) (nt : M.mem T N)
    (on : M.mem O N) (gn : M.mem G N) (yn : M.mem Y N)
    (pn : M.mem P N) (qn : M.mem Q N)
include tn l solve al nt on gn yn pn qn

/-- 先在 N 内取搜索参数，再任取一个外部解。若有后边压到旧支撑，
先给出实际交叠见证。其余情形收回起点图，并把分支回收失败落实到两条出边。 -/
theoremₛ Itp_edge_d.short_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F) (gen : Ra_generated_d k ω D V d a)
    (target : Ra_level_d Q Y) (qy : M.MemberSubset Q Y) (by' : M.mem b Y) :
    ∃ J A p r t s H, M.mem J N ∧ M.mem A N ∧ M.mem H N ∧ Itp_after_d α T i j J ∧
      It_rows_d J O G A p r t ∧ KPair_d M s i a ∧
      (∀ x y, Rd_entry_d x y H ↔ x = s ∧ y = b) ∧
      (Itp_maps_d k J O G P → ∀ B, Itb_match_d α T J O G A Y P Q A H B →
        Itp_overlap_d k ω T O G R P ∨ (∃ g, M.mem g N ∧ Spred_s1_emb_d I V D Y Q g ∧ Rd_entry_d a b g ∧
          Itp_last_d T J O G A Y P Q H B i V D g) ∧
        (M.mem B N ∨ Itp_pad_fork_d k ω T O G R P ∨ Itp_repeat_d k ω T O G R P)) := by
  have graph := tree.diagram
  have ja := (graph.order.bound _ _ (graph.map_bound_l Z step.map)).2
  haveₛ⟨J,jn,tail⟩ := step.pred.after_l k graph.order tn ne l al nt ja
  have diag := (graph.atomic_l Z tree.omega).tail_l k tail.sub
  haveₛ⟨A,p,r,t,an,rows,_⟩ := itb_search_l k tn ne l solve diag al nt jn on gn
  have av : M.mem a V := by
    haveₛ⟨_,_,_,_,_,_,_,seed,hull⟩ := gen
    exact hull.1 a ((seed a).mpr (.inr rfl))
  haveₛ⟨s,tag⟩ := I.total i a
  have sa := (rows.tags.nodes _).mpr ⟨i,a,tail.start,tag,(step.source.domain _).mp av⟩
  have cl := rt_rd_closed_l tn ne l k
  haveₛ⟨v,vn,key⟩ := cl.pair_l k (tn _ an _ sa) (tn _ yn _ by')
  haveₛ⟨H,hn,one⟩ := cl.exists_l k .pair vn vn vn
  have mark : Rd_entry_d s b H := ⟨v,key,(one v).mpr (.inl rfl)⟩
  refine ⟨J,A,p,r,t,s,H,jn,an,hn,tail,rows,tag,?_,?_⟩
  · intro x y
    refine ⟨?_,?_⟩
    · rintro ⟨u,ux,uh⟩
      have eq := ((one u).mp uh).elim id id
      exact kpair_injective_l M (eq ▸ ux) key
    · rintro ⟨rfl,rfl⟩
      exact mark
  intro maps B ans
  haveₛ⟨_,crit,_⟩ := step.action.critical
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro disjoint
  have fix := (step.below_l CM tree models tail).resolve_left disjoint
  have tr := crit.ordinal.transitive
  haveₛ⟨g,inside,emb,ab,all⟩ := ans.return_root_l Z tree.omega diag maps target qy tr gen fix
    tail.start step.source av by' tag mark tn ne l solve al nt jn on gn yn pn qn hn rows.tags
  refine ⟨⟨g,inside,emb,ab,(all B ans).2⟩,Classical.or_iff_not_imp_right.mpr ?_⟩
  intro ok
  have ty := target.elim fun _ w => ja_value_trans_l (ZF.models_kpi_l Z) w.2
  apply ans.return_l k tn ne l solve diag al nt jn on gn rows.tags ty yn pn qn an hn
  intro B' other
  exact Classical.byContradiction fun diff => ok ((ans.collision_l CM tree models diag maps qy other rows
    target tr gen fix tail.between tail.start step.source av by' tag mark (Ne.symm diff)).resolve_left disjoint)

end

end YesMetaZFC.SetTheory.LargeCardinal
