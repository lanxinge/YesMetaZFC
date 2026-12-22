import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameEvaluation

/-! # 只在低层上量化的名字与测试

有限幂由低层中所有合法元组刻画。名字的合法性和逆像测试只访问低层，
最后一步只问片段 R，不使用超幂图或整张扩张子。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

set_predicate Eg_power_d / eg_power_m (V d n D) in M :=
  ⟪∀ s ∈ V, s ∈ D ↔ Fn0_d(n,d,s)⟫

theoremₛ eg_power_delta_l {m} (V d n D : Term m) : (eg_power_m V d n D).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (fn0_delta_l ..))

set_predicate Eg_code_d / eg_code_m (ω V d χ C n q f) in M using (Extensional M) :=
  ⟪n ∈ ω ∧ Co_inj0_d(n,χ,q) ∧ f ∈ V ∧ ∃ D ∈ V, Eg_power_d(V,d,n,D) ∧ Fn0_d(D,C,f)⟫

theoremₛ eg_code_delta_l {m} (ω V d χ C n q f : Term m) : (eg_code_m ω V d χ C n q f).IsDelta0 :=
  .conj (.mem ..) (.conj (co_inj0_delta_l ..) (.conj (.mem ..)
    (.existsMem _ (.conj (eg_power_delta_l ..) (fn0_delta_l ..)))))

set_predicate Eg_ask_d / eg_ask_m (V d C R n q f x) in M :=
  ⟪∃ D ∈ V, Eg_power_d(V,d,n,D) ∧ ∃ P ∈ V, Eg_inverse_d(D,C,f,x,P) ∧ rd_entry0_sat_l(q,P,R)⟫

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (dv : M.mem d V)
include Z hw ob lv dv

theoremₛ Eg_power_d.space_l (nw : M.mem n ω) (Dv : M.mem D V) (loc : Eg_power_d V d n D) :
    Ep_space_d d n D := by
  have tr := ja_value_trans_l K lv
  intro s
  refine ⟨fun h => (loc s (tr D Dv s h)).mp h,fun fn => ?_⟩
  haveₛ sv := rd_finite_seq_mem_l via [(ja_value_closed_l K ob lv).1, dv, fn0_function_l k (fn.mono_target_l (tr _ dv))]
  exact (loc s sv).mpr fn

theoremₛ eg_code_iff_l : Eg_code_d ω V d χ C n q f ↔ Eg_name_d ω V d χ C n q f := by
  constructor
  · rintro ⟨nw,inj,fv,D,Dv,loc,fn⟩
    exact ⟨nw,inj,fv,D,loc.space_l Z hw ob lv dv nw Dv,fn⟩
  · rintro ⟨nw,inj,fv,fn⟩
    obtain_dep ⟨D,Dv,space⟩ := ja_finite_space_l Z hw ob lv dv nw
    have sp : Ep_space_d d n D := fun s => (space s).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
    exact ⟨nw,inj,fv,D,Dv,fun s _ => sp s,fn.at_l Z.1 sp⟩

omit dv in
/-- 所有合法测试对象都已经属于低层，与选取的支撑无关。 -/
theoremₛ Eg_arity_d.low_l (cx : Rd_closed_d X) (agree : Ra_agree_d d V X)
    (mw : M.mem m ω) (xx : M.mem x X) (ar : Eg_arity_d d m x) : M.mem x V := by
  obtain_dep ⟨D,Dv,space⟩ := ja_finite_space_l Z hw ob lv agree.index mw
  exact agree.subset_l k (ja_value_closed_l K ob lv).1 cx Dv xx
    fun s h => (space s).mpr (fn0_function_l k (ar s h))

/-- 对任意低层集合 x，只用低片段判定一个名字的值是否属于 j(x)。 -/
theoremₛ Eg_name_d.belongs_l (vx : M.MemberSubset V X) (cv : M.mem C V)
    (emb : Ra_delta_map_d k X Y j) (trace : Eg_trace_d ω d L X j F)
    (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
    (name : Eg_name_d ω V d χ C n q f) (val : Ee_value_d j q f a)
    (xv : M.mem x V) (xz : Rd_entry_d x z j) :
    M.mem a z ↔ Eg_ask_d V d C R n q f x := by
  obtain_dep ⟨D,P,Dv,sp,pv,inv,query⟩ := name.inverse_l Z emb trace cl piece hw ob lv dv vx cv val xv xz
  apply query.trans
  refine ⟨fun h => ⟨D,Dv,fun s _ => sp s,P,pv,inv,h⟩,?_⟩
  rintro ⟨E,ev,loc,Q,_,test,qr⟩
  have sp' := loc.space_l Z hw ob lv dv name.1 ev
  obtain rfl := Z.1.eq_of_same_members D E (fun s => (sp s).trans (sp' s).symm)
  have eq : Q = P := Z.1.eq_of_same_members Q P fun s =>
    ⟨fun h => (inv.2 s (test.1 s h)).mpr ((test.2 s (test.1 s h)).mp h),
      fun h => (test.2 s (inv.1 s h)).mpr ((inv.2 s (inv.1 s h)).mp h)⟩
  exact eq ▸ qr

/-- 原支撑 a 可以越过 χ。等价式右边只查代表 a 的低名字 (q,f)。 -/
theoremₛ Eg_name_d.ask_iff_l (vx : M.MemberSubset V X) (cv : M.mem C V)
    (emb : Ra_delta_map_d k X Y j) (trace : Eg_trace_d ω d L X j F)
    (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
    (name : Eg_name_d ω V d χ C n q f) (val : Ee_value_d j q f a)
    (mw : M.mem m ω) (inj : Co_inj0_d m L a) (xv : M.mem x V) (ar : Eg_arity_d d m x) :
    Eg_hit_d F a x ↔ Eg_ask_d V d C R n q f x := by
  have xx := vx _ xv
  obtain_dep ⟨z,_,xz⟩ := emb.inject.1.2.2 x xx
  have hit : Eg_hit_d F a x ↔ M.mem a z := (trace m mw a inj x xx).trans
    ⟨fun ⟨_,y,xy,ay⟩ => emb.inject.1.1.2 x y z xy xz ▸ ay,fun h => ⟨ar,z,xz,h⟩⟩
  exact hit.trans (name.belongs_l Z hw ob lv dv vx cv emb trace cl piece val xv xz)

end YesMetaZFC.SetTheory.LargeCardinal
