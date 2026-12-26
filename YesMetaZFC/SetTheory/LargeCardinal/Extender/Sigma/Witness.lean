import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Decision
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptableHeight

/-! # 正次数商中的一级存在见证
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f g P i x a b A V n t h H D F : M.Domain}
variable {p u v w α m B L Q U K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (src : Eu_base_d k ω c X B R d H P kind)
include Z src

/-- 在原支撑 a 上把非空子域 Q 中的部分函数延拓为代表。
通过收缩有限幂，在 Q 上逐点保留原值，Q 本身不必属于测度。 -/
theoremₛ Eu_base_d.extend_l (nw : M.mem n ω) (key : Co_inj0_d n L a) (sp : Ep_space_d d n D)
    (dx : M.mem D X) (qx : M.mem Q X) (qd : M.MemberSubset Q D) (ne : ∃ t, M.mem t Q)
    (fn : Fn0_d Q X f) (def' : Ru_graph_d k ω c X kind f) :
    ∃ p g, Eg_word_d ω P d L X p ∧ Rd_triple_d p n a g ∧
      ∀ e, Fn0_d L d e → ∀ t, Cp0_d n L d a e t → M.mem t Q →
        ∀ w, Ew_value_d d L p e w → Rd_entry_d t w f := by
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := src.levels
  have oa := cut.ordinal
  have lx := cut.level
  have tr := ja_value_trans_l K lx
  haveₛ⟨u,ux,inc,fixed⟩ := ja_inclusion_l Z oa lx qx dx qd
  haveₛ⟨h,hx,fh,_,back⟩ := ja_retract_l Z oa lx dx qx ne ux inc
  haveₛ⟨g,comp,gg⟩ := src.ready.comp_l Z src.omega oa lx src.model src.amenable
    (tr _ dx) (tr _ qx) (fn0_of_function_l k fh) fn hx def'
  haveₛ⟨p,code⟩ := pc_triple_exists_l k n a g
  refine ⟨p,g,⟨n,a,g,code,nw,key,(src.pool _).mpr gg,D,sp,comp.1⟩,code,?_⟩
  intro e fe t ct tq w pw
  haveₛ⟨t',ct',tw⟩ := (Ew_value_d.read_l code).mp pw
  obtain rfl := cp0_unique_l Z.1 key.1 fe ct' ct
  exact (comp.value_l (fn0_of_function_l k fh) fn (back _ _ (fixed _ tq))).mp tw

variable {l : Nat} {ps : Fin l → M.Domain} {Φ : (Fin (l+1) → M.Domain) → Prop}
    (base : Ew_source_d k ω d L H F) (nodes : ∀ i, Eg_word_d ω P d L X (ps i))
include base nodes

/-- 对测度一的输入在原结构中统一选值。将整个有限幂收缩到该正集，
复合得到一个处处有定义的正次数代表，且在原正集上不改变所选的值。 -/
theoremₛ Eu_base_d.realize_l {Ψ : (Fin (l+1) → M.Domain) → Prop}
    (defΨ : Ru_def_d src.model kind Ψ)
    (yes : Eu_true_d ω d L F ps (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v) ∧
      ∀ y, M.mem y X → (Ψ (Fin.cases y v) ↔ y = x))) :
    ∃ p, Eg_word_d ω P d L X p ∧ Eu_true_d ω d L F (Fin.cases p ps) Φ := by
  haveₛ⟨m,b,U,S,mw,mb,bu,su,force⟩ := yes
  haveₛ⟨n,a,D,nw,key,ba,dh,sp,_,fs,rep⟩ := src.common_l Z nodes mw mb
  haveₛ⟨V,av⟩ := base.measures.total _ _ nw key.1
  have ultra := base.measures.at_l Z.1 av key.1 sp
  haveₛ⟨Q,qv,hit⟩ := Ew_forces_d.pull_l Z base mw nw mb key ba bu av su force
  have qd := ultra.base.bounds _ qv
  haveₛ⟨_,_,_,_,lh,_,_,_,cut⟩ := src.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  have qx := sub _ (base.inside av qv)
  have dx := sub _ dh
  have oa := cut.ordinal
  have lx := cut.level
  haveₛ⟨f,fn,def',pick⟩ := src.ready.witness_l Z src.omega oa lx src.model src.amenable qx
    (fs := fs) (fun i => (src.pool _).mp (rep i).1)
    (fun i t _ => (fn0_function_l k ((rep i).2.1.at_l Z.1 sp)).1.2 t) defΨ (by
      intro t tq
      have ft := (sp t).mp (qd t tq)
      haveₛ⟨e,fe,ct⟩ := ew_extend_l Z base.nonempty key ft
      haveₛ⟨w,rows⟩ := ew_tuple_l fun i => ((rep i).2.1.at_l Z.1 sp).2.1 t (qd _ tq)
      exact ⟨w,fun i => (rows i).1,fun i => (rows i).2,
        hit e fe t ct tq w (fun i => (rep i).2.2 _ fe _ ct _ (rows i).2)⟩)
  haveₛ⟨p,_,node,_,keep⟩ := src.extend_l Z nw key sp dx qx qd (ultra.proper Q qv) fn def'
  refine ⟨p,node,n,a,V,Q,nw,key,av,qv,fun e fe t ct tq v eval => ?_⟩
  have tf := keep _ fe _ ct tq _ (eval 0)
  have ok := pick _ _ tf (fun i => v i.succ) fun i =>
    ((rep i).read_l Z (nodes i) fe ct).mp (eval i.succ)
  have same : Fin.cases (v 0) (fun i => v i.succ) = v := funext (Fin.cases rfl fun _ => rfl)
  exact same ▸ ok

/-- 已有全域偏选值时，逐点单值性由选值定理给出。 -/
theoremₛ Eu_base_d.select_l {Ψ : (Fin (l+1) → M.Domain) → Prop}
    (defΨ : Ru_def_d src.model kind Ψ) (select : Rdf_select_d X Φ Ψ)
    (yes : Eu_true_d ω d L F ps (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))) :
    ∃ p, Eg_word_d ω P d L X p ∧ Eu_true_d ω d L F (Fin.cases p ps) Φ := by
  have node i := nodes i
  refine src.realize_l Z base nodes defΨ (Ew_big_d.mono_l yes fun e fe good v eval => ?_)
  refine select v (fun i => ?_) (good v eval)
  haveₛ⟨x,xx,_,same⟩ := (node i).value_l k fe
  exact same _ (eval i) ▸ xx

/-- 一级矩阵先在实际参数上取规范见证，再把代表代入选值图。
因此即使代表图使用高一级的单表查询，见证也不会再升一次。 -/
theoremₛ Eu_base_d.witness_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d src.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (test : Rs_def_d src.model Φ)
    (yes : Eu_true_d ω d L F ps (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))) :
    ∃ p, Eg_word_d ω P d L X p ∧ Eu_true_d ω d L F (Fin.cases p ps) Φ := by
  haveₛ⟨Ψ,defΨ,select⟩ := Rs_def_d.select_l Z src.omega oa lx src.model src.amenable old test
  exact src.select_l Z base nodes (src.first_l Z defΨ) select yes

end YesMetaZFC.SetTheory.LargeCardinal
