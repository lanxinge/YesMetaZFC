import YesMetaZFC.Model.Forcing.Ground.ProductProjection
import YesMetaZFC.Model.Forcing.Ground.DenseEnumeration
import YesMetaZFC.SetTheory.LargeCardinal.Demand.ArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Return
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Target
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Pending

/-! # 全乘积稠密任务的出生表

深度 t 的旧表保存前 t 个出生模型的完整枚举行在当前模型中的像。
当前模型的枚举行单独保存；推进时将它追加为第 t 行，再沿实际根图运输整张表。
任务游标独立于吸收轮号，允许一个有限条件块占用多轮。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

structure Ab_birth_d (Ω X R P T t E e F : M.Domain) : Prop where
  family : Df_family_d X P T E
  enumeration : Td_enum_d Ω X R E e
  history : Td_depth_d I Ω X R E t F

set_predicate Ab_birth_native_d / ab_birth_m (Ω X R P T t E e F) in M using I satisfies ab_birth_read_l :=
  ⟪df_family_sat_l(X, P, T, E) ∧ td_enum_sat_l(Ω, X, R, E, e) ∧
    td_depth_sat_l(Ω, X, R, E, t, F)⟫

theorem ab_birth_sat_l (hE : Extensional M) {n} (ρ : Env M n) (Ω X R P T t E e F : Term n) :
    Formula.satisfies ρ (ab_birth_m Ω X R P T t E e F) ↔
      Ab_birth_d I (Ω.eval ρ) (X.eval ρ) (R.eval ρ) (P.eval ρ) (T.eval ρ) (t.eval ρ) (E.eval ρ) (e.eval ρ) (F.eval ρ) := by
  rw [ab_birth_read_l I hE]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.family,h.enumeration,h.history⟩⟩

/-- 游标 k 读取出生编号 (i,l)；当前出生行尚未进入旧表时直接读取其完整枚举。 -/
set_predicate Ab_pick_d / ab_pick_m (Ω t F e k D) in M using I :=
  ⟪∀ i l p,
    i ∈ Ω → l ∈ Ω → scc_ord_pair(i, l, k) → eb_pair(p, i, l) →
    ((i ∈ t ∧ esp_entry(p, D, F)) ∨ (esp_eq(i, t) ∧ esp_entry(l, D, e)))⟫

variable (hZF : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP hZF)

/-- 初始历史为空，但当前模型的全部稠密集已经实际枚举。 -/
theorem ab_birth_zero_l {Ω c X R : M.Domain} (hΩ : M.IsOmega Ω)
    (source : Smem_d J c X R) (trans : M.TransitiveSet X)
    (native : (smdl_structure_l J (R := R) source.1.2.1).Models ZF)
    (count : M.CardinalLessOrEqual J X Ω)
    (P T : (smdl_structure_l J (R := R) source.1.2.1).Domain)
    (order : Cond_order_d (smdl_structure_l J (R := R) source.1.2.1) P T P) :
    ∃ t E e F, (∀ x, ¬ M.mem x t) ∧ Ab_birth_d J Ω X R P.val T.val t E e F := by
  obtain_dep ⟨E,family,e,fn,onto⟩ := source.dense_enumeration_l hZF trans native count P T order
  have family' := (df_family_read_l J hZF.1 source trans (ZF.modelsKP native) P T E).mpr family
  have enum : Td_enum_d Ω X R E.val e :=
    ⟨(fn0_of_function_l (ZF.modelsKP hZF) fn).mono_target_l (trans E.val E.property),
      fun _ D edge => (source.2 D E.val).mpr ⟨trans E.val E.property D (fn.output_mem_of_pairMember edge),
        E.property,fn.output_mem_of_pairMember edge⟩,
      fun D _ hD => onto D ((source.2 D E.val).mp hD).2.2⟩
  obtain_dep ⟨t,F,empty,table,_⟩ := td_depth_zero_l J (X := X) (R := R) (U := E.val) (z := P.val) hΩ
  exact_pack ⟨t,E.val,e,F,empty,⟨family',enum,table⟩⟩

/-- 旧出生行和本轮完整枚举行一并运输，目标的当前枚举重新覆盖其全部稠密集。 -/
theorem Ab_birth_d.step_l {Ω c X R c' X' R' j t E e F : M.Domain}
    (hΩ : M.IsOmega Ω) (source : Smem_d J c X R) (target : Smem_d J c' X' R')
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet X') (map : Smap_d J Ω c c' X X' j)
    (native : (smdl_structure_l J (R := R) source.1.2.1).Models KP)
    (native' : (smdl_structure_l J (R := R') target.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual J X' Ω)
    {P T : (smdl_structure_l J (R := R) source.1.2.1).Domain}
    {P' T' : (smdl_structure_l J (R := R') target.1.2.1).Domain}
    (old : Ab_birth_d J Ω X R P.val T.val t E e F)
    (pP : Rd_entry_d P.val P'.val j) (tT : Rd_entry_d T.val T'.val j) :
    ∃ t' E' e' F', M.SuccessorOf t' t ∧ Ab_birth_d J Ω X' R' P'.val T'.val t' E' e' F' ∧
      Rd_entry_d E E' j ∧ ∀ p D, Rd_entry_d p D F' ↔ Td_depth_next_d Ω t F e j p D := by
  let E₀ : (smdl_structure_l J (R := R) source.1.2.1).Domain := ⟨E,old.family.inside⟩
  obtain_dep ⟨E',family,eE⟩ := old.family.image_l J hZF hΩ source target xt yt map native native'
    (E := E₀) pP tT
  have transport D D' (edge : Rd_entry_d D D' j) (letter : Rd_entry_d D E R) : Rd_entry_d D' E' R' :=
    (map.relation_l J hZF hΩ source.1 target.1 edge eE).mp letter
  obtain_dep ⟨t',F',succ,table,law⟩ := old.history.step_l hZF hΩ map.1.1 transport old.enumeration.function old.enumeration.letters
  -- 可数性来自目标载体；反向函数仅在原单射像外使用一个实际稠密集。
  obtain_dep ⟨o,_,ho⟩ := hΩ.1.1
  obtain_dep ⟨D,hD,oD⟩ := old.enumeration.function.2.1 o ho
  obtain_dep ⟨D',hD',dD⟩ := map.1.1.2.2 D hD
  have nonempty : M.mem D' E' := ((target.2 D' E').mp (transport D D' dD (old.enumeration.letters o D oD))).2.2
  obtain_dep ⟨a,fa⟩ := ZF.exists_inclusionInjection hZF J (yt E' family.inside)
  obtain_dep ⟨b,fb⟩ := count
  obtain_dep ⟨c,fc⟩ := ZF.exists_compositionInjection hZF J fa fb
  obtain_dep ⟨e',fn,onto⟩ := countable_surjection_zf_l hZF ⟨c,fc⟩ ⟨D',nonempty⟩
  have enum : Td_enum_d Ω X' R' E' e' :=
    ⟨(fn0_of_function_l (ZF.modelsKP hZF) fn).mono_target_l (yt E' family.inside),
      fun _ D edge => (target.2 D E').mpr ⟨yt E' family.inside D (fn.output_mem_of_pairMember edge),
        family.inside,fn.output_mem_of_pairMember edge⟩,
      fun D _ hD => onto D ((target.2 D E').mp hD).2.2⟩
  exact_pack ⟨t',E',e',F',succ,⟨family,enum,table⟩,eE,law⟩

/-- 游标不超过当前出生深度时，规范配对的第一坐标必已出生。 -/
theorem Ab_birth_d.pick_l {Ω X R P T t E e F k : M.Domain} (hΩ : M.IsOmega Ω)
    (old : Ab_birth_d J Ω X R P T t E e F) (hk : M.MemberSubset k t) :
    ∃ D, M.mem D X ∧ Rd_entry_d D E R ∧ Ab_pick_d J Ω t F e k D := by
  classical
  by_cases code : ∃ i l, M.mem i Ω ∧ M.mem l Ω ∧ Oc_pair_d J i l k
  · obtain_dep ⟨i,l,hi,hl,pair⟩ := code
    have bound := oc_pair_left_bound_l J hZF hΩ hi hl pair
    have sub : M.MemberSubset i t := fun a ha => hk a (bound a ha)
    have oi := hΩ.members_areOrdinals (ZF.modelsKP hZF) i hi
    have ot := hΩ.members_areOrdinals (ZF.modelsKP hZF) t old.history.natural
    obtain_dep ⟨p,ip⟩ := (J).total i l
    have value : ∃ D, M.mem D X ∧ Rd_entry_d D E R ∧
        ((M.mem i t ∧ Rd_entry_d p D F) ∨ (i = t ∧ Rd_entry_d l D e)) := by
      rcases oi.trichotomy hZF.1 ot (KP.difference_exists_d (ZF.modelsKP hZF))
          (KP.intersection_exists_d (ZF.modelsKP hZF) i t) with eq | it | ti
      · obtain_dep ⟨D,hD,edge⟩ := old.enumeration.function.2.1 l hl
        exact ⟨D,hD,old.enumeration.letters l D edge,Or.inr ⟨hZF.1.eq_of_same_members i t eq,edge⟩⟩
      · obtain_dep ⟨W,product,fn⟩ := old.history.table
        obtain_dep ⟨D,hD,edge⟩ := fn.2.1 p ((product p).mpr ⟨i,it,l,hl,ip⟩)
        exact ⟨D,hD,old.history.letters p D edge,Or.inl ⟨it,edge⟩⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) t (sub t ti)).elim
    obtain_dep ⟨D,hD,letter,value⟩ := value
    refine ⟨D,hD,letter,?_⟩
    intro i' l' p' _ _ pair' ip'
    obtain_dep ⟨ei,el⟩ := oc_pair_injective_l J hZF pair' pair
    subst i' l'
    exact (J).unique ip ip' ▸ value
  · obtain_dep ⟨o,_,ho⟩ := hΩ.1.1
    obtain_dep ⟨D,hD,edge⟩ := old.enumeration.function.2.1 o ho
    exact ⟨D,hD,old.enumeration.letters o D edge,fun i l _ hi hl pair _ => (code ⟨i,l,hi,hl,pair⟩).elim⟩

/-- 原任务的出生编号不变；原当前行在下一步转为历史行。 -/
theorem Ab_pick_d.step_l {Ω t F e k D t' F' e' D' j : M.Domain}
    (pick : Ab_pick_d I Ω t F e k D) (succ : M.SuccessorOf t' t)
    (law : ∀ p y, Rd_entry_d p y F' ↔ Td_depth_next_d Ω t F e j p y)
    (image : Rd_entry_d D D' j) : Ab_pick_d I Ω t' F' e' k D' := by
  intro i l p hi hl pair ip
  have old := pick i l p hi hl pair ip
  refine Or.inl ⟨?_,(law p D').mpr ⟨i,l,D,ip,hl,old,image⟩⟩
  exact (succ i).mpr (old.elim (fun h => Or.inl h.1) (fun h => Or.inr (h.1 ▸ fun _ => Iff.rfl)))

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 从实际有限前缀启动 7.23 吸收

由前缀滤子列构造专用博弈的小泛型集合。原前缀扩张与该小扩张保持地参数同构；
随后对每个指定实数调用同一实际吸收工厂，保留原树的返回枝和返回因子。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
theorem ag_absorb_prefix_l {Ω c X R d Y S θ π F : M.Domain} (hΩ : M.IsOmega Ω)
    (certificate : Zc_model_d I Ω c X R) (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (count : M.CardinalLessOrEqual I X Ω)
    (targetRank : V_d I θ Y) (target : Smem_d I d Y S) (embed : Smap_d I Ω c d X Y π)
    {ω κ δ B Z A n m C T : (smdl_structure_l I (R := R) certificate.model.2.1).Domain}
    (hw : (smdl_structure_l I (R := R) certificate.model.2.1).IsOmega ω)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hΩ)))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hΩ)))) δ Z)
    (letters : (smdl_structure_l I (R := R) certificate.model.2.1).mem B Z)
    (inh : ∃ x, (smdl_structure_l I (R := R) certificate.model.2.1).mem x B)
    (small : (smdl_structure_l I (R := R) certificate.model.2.1).mem κ δ)
    (stage : Fp_prefix_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) ω A m C T)
    (hn : (smdl_structure_l I (R := R) certificate.model.2.1).mem n ω)
    (hm : (smdl_structure_l I (R := R) certificate.model.2.1).mem m ω)
    (succ : (smdl_structure_l I (R := R) certificate.model.2.1).SuccessorOf m n)
    (fa : (smdl_structure_l I (R := R) certificate.model.2.1).IsSetFunction
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hΩ)))) A)
    (alphabet : Entry_d (smdl_structure_l I (R := R) certificate.model.2.1) n κ A)
    (hκ : (smdl_structure_l I (R := R) certificate.model.2.1).IsUncountableCardinal
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hΩ)))) ω κ)
    (bound : ∀ i α, (smdl_structure_l I (R := R) certificate.model.2.1).mem i m →
      Entry_d (smdl_structure_l I (R := R) certificate.model.2.1) i α A →
        (smdl_structure_l I (R := R) certificate.model.2.1).MemberSubset α κ)
    (generic : Generic_d (smdl_structure_l I (R := R) certificate.model.2.1) C T C
      (fun q => (smdl_structure_l I (R := R) certificate.model.2.1).mem q C ∧ Fp_ready_d I m.val F q.val)) :
    let N := smdl_structure_l I (R := R) certificate.model.2.1
    let hNZF := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
    let H := fun q : N.Domain => N.mem q C ∧ Fp_ready_d I m.val F q.val
    ∃ p : Ag_forcing_d hNZF ω κ δ B, ∃ s : Ag_system_d hNZF p,
      ∃ a Γ : N.Domain, ∃ K z : M.Domain,
        H a ∧ Dmap_at_d p.Q p.T p.Q C T C Γ a ∧ M.MemberSubset K p.Q.val ∧
        (∀ q : N.Domain, M.mem q.val K ↔ Pull_generic_d N Γ H q) ∧
        Generic_d N p.Q p.T p.Q (fun q => M.mem q.val K) ∧
        Miso_over_d (extension_l N hNZF p.Q p.T p.Q (fun q => M.mem q.val K)) (extension_l N hNZF C T C H)
          (Gval_d N p.Q p.T p.Q (fun q => M.mem q.val K)) (Gval_d N C T C H) ∧
        (∀ a, ¬ M.mem a z) ∧
        ∀ x, Fn0_d Ω B.val x → ∃ f,
          Ag_trace_d hZF Ω B.val s.A.val s.F₀.val s.R₀.val f x K ∧
          Ag_return_d hZF Ω z c X d Y π (fun i => (s.aux_params_l hNZF i).val) f K x := by
  let N := smdl_structure_l I (R := R) certificate.model.2.1
  have hN := certificate.native_l I hZF hΩ
  obtain_dep ⟨p,s,z,empty,absorb⟩ :=
    ag_absorb_l hZFC hΩ certificate source trans count targetRank target embed hw woodin rank letters inh small
  have ki : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have kf := smem_full_l I source trans
  obtain_dep ⟨a,Γ,K,ha,reg,sub,read,genericK,iso⟩ := fp_ground_comparison_l hN hZF Subtype.val ki kf
    stage hw hn hm succ fa alphabet hκ bound p.small_space p.small_order p.small_edges generic
  exact_pack ⟨p,s,a,Γ,K,z,ha,reg,sub,read,genericK,iso,empty,fun x fx => absorb K x sub genericK fx⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 实际吸收帧的后继

由帧中相邻的 Woodin 自动恢复全部吸收参数，沿原返回枝推进同一个有限任务。
新集合记录保留旧滤子前缀、返回复合式及任务终点；到达终点时给出真正的稠密集命中。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 这一轮实际使用的原树、所选枝和极限根腿。 -/
noncomputable def Ab_round_d (Z : M.Models ZF) (Ω c d N W j : M.Domain) : Prop :=
  ∃ z T Q G E B P, (∀ x, ¬ M.mem x z) ∧
    It_tree_d Z Ω c Ω T Q G E ∧ It_copyable_d Z Ω c T Q G E ∧ It_branch_d Ω T B ∧
    It_cone_d (kp_pair_l (ZF.modelsKP Z)) Ω B Q G d N W P ∧ Rd_entry_d z j P

theorem Ab_frame_d.next_pending_l {Ω cY Y S θ i D m d x : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_frame_d I Ω cY Y v) (hΩ : M.IsOmega Ω)
    (targetRank : V_d I θ Y) (target : Smem_d I cY Y S)
    (hi : M.mem i Ω) (succ : M.SuccessorOf (v 7) i)
    (task : Ab_task_d I Ω v D m d) (active : M.mem (v 7) m) (fx : Fn0_d Ω Ω x) :
    ∃ r : M.Domain, ∃ v' : Fin 14 → M.Domain, ∃ j K D' d',
      Rt_tuple_d v' r ∧ Ab_frame_d I Ω cY Y v' ∧
      Smap_d I Ω (v 0) (v' 0) (v 1) (v' 1) j ∧ It_comp_d j (v' 3) (v 3) ∧
      M.SuccessorOf (v' 7) (v 7) ∧ M.IsRestrictionOf I (v 10) (v' 10) (v 7) ∧ Entry_d M (v 7) K (v' 10) ∧
      Rd_entry_d (v 4) (v' 4) j ∧ Rd_entry_d (v 5) (v' 5) j ∧ Rd_entry_d (v 6) (v' 6) j ∧
      Rd_entry_d (v 8) (v 8) j ∧ (∀ q, M.mem q (v 8) → Rd_entry_d q q j) ∧
      Rd_entry_d D D' j ∧ Rd_entry_d d d' j ∧ Ab_task_d I Ω v' D' m d' ∧
      (v' 7 = m → M.mem d' (v' 11)) ∧ v' 13 = x ∧
      Ab_round_d hZF Ω (v 0) (v' 0) (v' 1) (v' 2) j := by
  -- 一、恢复帧的原模型，并从相邻 Woodin 取得本轮小坍缩与吸收参数。
  let N := smdl_structure_l I (R := v 2) h.model.1.2.1
  have native := ZFC.models_zf_l (h.theory.native_l I hZF hΩ)
  let J := kp_pair_l (ZF.modelsKP native)
  obtain_dep ⟨hω,hA,hP,hU,hn,hC,hT,_⟩ := h.inside
  let ω : N.Domain := ⟨Ω,hω⟩
  let A : N.Domain := ⟨v 4,hA⟩
  let P : N.Domain := ⟨v 5,hP⟩
  let U : N.Domain := ⟨v 6,hU⟩
  let n : N.Domain := ⟨v 7,hn⟩
  let C : N.Domain := ⟨v 8,hC⟩
  let T : N.Domain := ⟨v 9,hT⟩
  let i₀ : N.Domain := ⟨i,h.transitive Ω hω i hi⟩
  let m₀ : N.Domain := ⟨m,h.transitive Ω hω m task.finite⟩
  let D₀ : N.Domain := ⟨D,task.dense_inside⟩
  let d₀ : N.Domain := ⟨d,task.condition_inside⟩
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I h.model h.transitive
  have member {a b : N.Domain} : M.mem a.val b.val ↔ N.mem a b :=
    image_member_l (M := N) (N := M) Subtype.val inj full
  obtain_dep ⟨hw,sequence,product,stage⟩ := (ab_kernel_read_l I h.model h.transitive native ω A P U n C T).mp h.kernel
  have hn₀ : N.mem n ω := member.mp h.index
  have hi₀ : N.mem i₀ ω := member.mp hi
  have sn : N.SuccessorOf n i₀ := (image_successor_iff_l (ZF.modelsKP native) hZF.1 Subtype.val inj full).mpr succ
  obtain_dep ⟨κ,δ,V,smallAlphabet,alphabet,uncountable,below,woodin,rank,letters,bound⟩ :=
    sequence.successor_l J native hw hi₀ sn
  obtain_dep ⟨W,range⟩ := ZF.exists_range_of_setFunction native J sequence.function sequence.domain
  have fa : N.IsSetFunctionFromTo J A ω W := ⟨sequence.function,sequence.domain,fun k hk => by
    obtain ⟨α,edge⟩ := (sequence.domain k).mp hk
    exact ⟨α,(range α).mpr ⟨k,edge⟩,edge⟩⟩
  have generic := ((h.model.generic_code_l I hZF.1 h.transitive (ZF.modelsKP native) C T C (v 11)).mp h.generic).2
  have eq : (fun q : N.Domain => M.mem q.val (v 11)) =
      (fun q => N.mem q C ∧ Fp_ready_d I n.val (v 10) q.val) :=
    funext fun q => propext ((h.accepted q.val).trans (and_congr (member (a := q) (b := C)) Iff.rfl))
  rw [eq] at generic
  -- 二、原前缀比较产生实际小泛型；同一返回枝推进已选条件的下一坐标。
  have inhabited : ∃ y, N.mem y ω := hw.1.1.imp fun _ h => h.2
  obtain_dep ⟨p,s,a,Γ,H,z,ha,map,subH,read,_,_,empty,absorb⟩ :=
    ag_absorb_prefix_l hZFC hΩ h.theory h.model h.transitive h.count targetRank target h.returns
      hw woodin rank letters inhabited below stage hi₀ hn₀ sn sequence.function smallAlphabet uncountable bound generic
  obtain_dep ⟨f,_,returned⟩ := absorb x fx
  have fd := (ab_block_read_l I h.model h.transitive (ZF.modelsKP native) ω A m₀ d₀).mp task.block
  have dense := (h.model.dense_code_l I hZF.1 h.transitive (ZF.modelsKP native) P U P D₀).mp task.dense
  have seq : M.IsSequenceOfLength I (v 10) n.val :=
    ⟨hΩ.members_areOrdinals (ZF.modelsKP hZF) n.val h.index,h.function,h.domain⟩
  obtain_dep ⟨_,_,T₀,Q₀,G₀,E₀,b,_,_,_,tree,copy,_,_,wf,r,σ,ret,square,count,cert,e,elem,values,en,em,
      product',dense',hit',fd',n',C',T',F',K,Z,sn',hn',bound',seq',keep,last,ready,_,stage',_,members,_,gset,done,
      _,_,_,B',_,name,_,_,_⟩ :=
    returned.pending_l hZF hΩ h.model h.transitive h.theory native s hw inhabited fa product stage hn₀
      (member.mp task.finite) (member.mp active) fd dense (member.mp task.hit) alphabet bound generic ha map subH read seq task.ready
  let N' := smdl_structure_l I (R := r.W) r.target.1.2.1
  have ew : e ω = r.w 0 :=
    Subtype.ext (r.map.1.1.1.2 _ _ _ (values ω) (r.images 0))
  have sequence' := sequence.image_l J (kp_pair_l (ZF.modelsKP r.native)) native.1 r.native.1 e elem
  rw [ew] at sequence'
  have kernel := (ab_kernel_read_l I r.target r.transitive r.native (r.w 0) (e A) (e P) (e U) n' C' T').mpr
    ⟨r.frame.omega,sequence',product',stage'⟩
  -- 三、把新模型、实际滤子及实数名字重新编码为可被下一轮直接读取的帧。
  let v' : Fin 14 → M.Domain := fun k =>
    [r.d,r.N,r.W,σ,(e A).val,(e P).val,(e U).val,n'.val,C'.val,T'.val,F',Z,B'.val,x].get k
  have frame : Ab_frame_d I Ω cY Y v' :=
    ⟨r.target,cert,r.transitive,count,ret,
      ⟨r.omega ▸ (r.w 0).property,(e A).property,(e P).property,(e U).property,n'.property,C'.property,T'.property,B'.property⟩,
      r.omega ▸ ((r.target.2 n'.val (r.w 0).val).mp hn').2.2,r.omega ▸ kernel,
      seq'.2.1,seq'.2.2,members,gset,fx,r.omega ▸ name⟩
  have block := (ab_block_read_l I r.target r.transitive (ZF.modelsKP r.native) (r.w 0) (e A) (e m₀) (e d₀)).mpr fd'
  have block' : Ab_block_d r.N Ω (e A).val m (e d₀).val := by
    simpa only [r.omega,em] using block
  -- 终点 m 固定，条件随原根图运输；完成时的命中由同一个新前缀泛型给出。
  have task' : Ab_task_d I Ω v' (e D₀).val m (e d₀).val :=
    ⟨(e D₀).property,(e d₀).property,task.finite,bound',
      (r.target.dense_code_l I hZF.1 r.transitive (ZF.modelsKP r.native) (e P) (e U) (e P) (e D₀)).mpr dense',
      ((r.target.2 (e d₀).val (e D₀).val).mp hit').2.2,block',ready⟩
  have inj' : Function.Injective (Subtype.val : N'.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have sn'' := image_successor_l (hEN := hZF.1) Subtype.val inj' (smem_full_l I r.target r.transitive) r.native.1 sn'
  have successor : M.SuccessorOf n'.val n.val := en ▸ sn''
  have fixed := s.fixed_prefix_l hZF hΩ h.model r.target h.transitive r.transitive r.map native hw inhabited
    r.fixed r.point stage hn₀ bound
  obtain_dep ⟨t,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF) v'
  exact_pack ⟨t,v',r.j,K,(e D₀).val,(e d₀).val,tuple,frame,r.map,square,successor,keep,last,
    values A,values P,values U,fixed.1,fixed.2,values D₀,values d₀,task',
    (fun eq => done (Subtype.ext (eq.trans em.symm))),rfl,⟨z,T₀,Q₀,G₀,E₀,b,r.P,empty,tree,copy,wf.1,r.cone,r.leg⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 出生任务表接入实际吸收后继

调度先从已出生行读取全乘积稠密集，再由前缀泛型选出有限任务。
每次吸收同时追加滤子与出生枚举行；原游标和原任务一起运输，且下一阶段已有空间推进游标。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 零历史及当前完整枚举都由帧本身构造，供首轮初始化。 -/
theorem Ab_frame_d.birth_zero_l {Ω cY Y : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_frame_d I Ω cY Y v) (hΩ : M.IsOmega Ω) :
    ∃ t E e B, (∀ a, ¬ M.mem a t) ∧ Ab_birth_d I Ω (v 1) (v 2) (v 5) (v 6) t E e B := by
  let N := smdl_structure_l I (R := v 2) h.model.1.2.1
  have native := ZFC.models_zf_l (h.theory.native_l I hZF hΩ)
  obtain_dep ⟨hω,hA,hP,hU,hn,hC,hT,_⟩ := h.inside
  let ω : N.Domain := ⟨Ω,hω⟩
  let A : N.Domain := ⟨v 4,hA⟩
  let P : N.Domain := ⟨v 5,hP⟩
  let U : N.Domain := ⟨v 6,hU⟩
  let n : N.Domain := ⟨v 7,hn⟩
  let C : N.Domain := ⟨v 8,hC⟩
  let T : N.Domain := ⟨v 9,hT⟩
  obtain_dep ⟨_,_,product,_⟩ := (ab_kernel_read_l I h.model h.transitive native ω A P U n C T).mp h.kernel
  exact ab_birth_zero_l hZF hΩ h.model h.transitive native h.count P U (product.order_l native)

/-- 任务来自指定出生编号的当前像；有限块由真实前缀泛型选择。 -/
theorem Ab_frame_d.scheduled_l {Ω cY Y t E e B k : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_frame_d I Ω cY Y v) (hΩ : M.IsOmega Ω)
    (birth : Ab_birth_d I Ω (v 1) (v 2) (v 5) (v 6) t E e B) (bound : M.MemberSubset k t) :
    ∃ D m d, Ab_pick_d I Ω t B e k D ∧ Ab_task_d I Ω v D m d ∧ M.mem (v 7) m := by
  obtain_dep ⟨D,inside,letter,pick⟩ := birth.pick_l hZF hΩ bound
  have dense := ((birth.family.members D).mp ((h.model.2 D E).mp letter).2.2).2
  obtain_dep ⟨m,d,task,active⟩ := h.select_l hZF hΩ inside dense
  exact_pack ⟨D,m,d,pick,task,active⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 同一原任务、出生表和返回图共同推进，旧游标在新出生深度内严格有界。 -/
theorem Ab_frame_d.next_scheduled_l {Ω cY Y S θ t E e B k D m d x : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_frame_d I Ω cY Y v) (hΩ : M.IsOmega Ω)
    (targetRank : V_d I θ Y) (target : Smem_d I cY Y S)
    (birth : Ab_birth_d I Ω (v 1) (v 2) (v 5) (v 6) t E e B) (succ : M.SuccessorOf (v 7) t)
    (hk : M.mem k Ω) (bound : M.MemberSubset k t) (pick : Ab_pick_d I Ω t B e k D)
    (task : Ab_task_d I Ω v D m d) (active : M.mem (v 7) m) (fx : Fn0_d Ω Ω x) :
    ∃ r : M.Domain, ∃ v' : Fin 14 → M.Domain, ∃ j K D' d' E' e' B',
      Rt_tuple_d v' r ∧ Ab_frame_d I Ω cY Y v' ∧
      Smap_d I Ω (v 0) (v' 0) (v 1) (v' 1) j ∧ It_comp_d j (v' 3) (v 3) ∧
      M.SuccessorOf (v' 7) (v 7) ∧ M.IsRestrictionOf I (v 10) (v' 10) (v 7) ∧ Entry_d M (v 7) K (v' 10) ∧
      Rd_entry_d (v 4) (v' 4) j ∧ Rd_entry_d (v 5) (v' 5) j ∧ Rd_entry_d (v 6) (v' 6) j ∧
      Rd_entry_d (v 8) (v 8) j ∧ (∀ q, M.mem q (v 8) → Rd_entry_d q q j) ∧
      Rd_entry_d D D' j ∧ Rd_entry_d d d' j ∧ Ab_task_d I Ω v' D' m d' ∧
      (v' 7 = m → M.mem d' (v' 11)) ∧ v' 13 = x ∧
      Ab_birth_d I Ω (v' 1) (v' 2) (v' 5) (v' 6) (v 7) E' e' B' ∧
      Rd_entry_d E E' j ∧ (∀ p Z, Rd_entry_d p Z B' ↔ Td_depth_next_d Ω t B e j p Z) ∧
      Ab_pick_d I Ω (v 7) B' e' k D' ∧ M.mem k (v 7) ∧
      Ab_round_d hZF Ω (v 0) (v' 0) (v' 1) (v' 2) j := by
  obtain_dep ⟨r,v',j,K,D',d',tuple,next,map,square,succ',keep,last,alphabet,product,order,
      fixed,points,denseImage,conditionImage,task',done,real,round⟩ :=
    h.next_pending_l hZFC hΩ targetRank target birth.history.natural succ task active fx
  let N := smdl_structure_l I (R := v 2) h.model.1.2.1
  let N' := smdl_structure_l I (R := v' 2) next.model.1.2.1
  have native := ZFC.models_zf_l (h.theory.native_l I hZF hΩ)
  have native' := ZFC.models_zf_l (next.theory.native_l I hZF hΩ)
  let P : N.Domain := ⟨v 5,h.inside.2.2.1⟩
  let T : N.Domain := ⟨v 6,h.inside.2.2.2.1⟩
  let P' : N'.Domain := ⟨v' 5,next.inside.2.2.1⟩
  let T' : N'.Domain := ⟨v' 6,next.inside.2.2.2.1⟩
  obtain_dep ⟨t',E',e',B',depth,birth',family,table⟩ := birth.step_l hZF hΩ h.model next.model
    h.transitive next.transitive map (ZF.modelsKP native) (ZF.modelsKP native') next.count
    (P := P) (T := T) (P' := P') (T' := T') product order
  have depthEq := depth.eq hZF.1 succ
  have available : M.mem k (v 7) := ordinal_down_l (ZF.modelsKP hZF)
    (hΩ.members_areOrdinals (ZF.modelsKP hZF) k hk)
    (hΩ.members_areOrdinals (ZF.modelsKP hZF) (v 7) h.index) bound succ.predecessor_mem
  exact_pack ⟨r,v',j,K,D',d',E',e',B',tuple,next,map,square,succ',keep,last,alphabet,product,order,
    fixed,points,denseImage,conditionImage,task',done,real,depthEq ▸ birth',family,table,
    pick.step_l I succ table denseImage,available,round⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 吸收与全乘积任务的统一队列状态

状态由实际帧、出生表、任务游标和有限条件块组成。块完成时已有严格的出生深度余量，
所以游标可递增；未完成时继续原块。这个不变量来自每个新任务至少消耗一轮。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

structure Ab_queue_d (Ω cY Y : M.Domain) (v : Fin 14 → M.Domain) (t E e B k D m d : M.Domain) : Prop where
  frame : Ab_frame_d I Ω cY Y v
  birth : Ab_birth_d I Ω (v 1) (v 2) (v 5) (v 6) t E e B
  stage : M.SuccessorOf (v 7) t
  cursor : M.mem k Ω
  bound : M.MemberSubset k t
  pick : Ab_pick_d I Ω t B e k D
  task : Ab_task_d I Ω v D m d
  done : v 7 = m → M.mem k t ∧ M.mem d (v 11)

set_predicate Ab_queue_native_d / ab_queue_m (Ω cY Y v:14 t E e B k D m d) in M using I satisfies ab_queue_read_l :=
  ⟪ab_frame_sat_l(Ω, cY, Y, v) ∧ ab_birth_sat_l(Ω, v[1] , v[2] , v[5] , v[6] , t, E, e, B) ∧
    ee_test_succ(v[7] , t) ∧ k ∈ Ω ∧ k ⊆ t ∧ Ab_pick_d(Ω, t, B, e, k, D) ∧ ab_task_sat_l(Ω, v, D, m, d) ∧
    (esp_eq(v[7] , m) → k ∈ t ∧ d ∈ v[11])⟫

@[simp] theorem ab_queue_closed_l {n} (Ω cY Y : Term n) (v : Fin 14 → Term n) (t E e B k D m d : Term n)
    (hΩ : Ω.freeSupport = []) (hcY : cY.freeSupport = []) (hY : Y.freeSupport = []) (hv : ∀ i, (v i).freeSupport = [])
    (ht : t.freeSupport = []) (hE : E.freeSupport = []) (he : e.freeSupport = []) (hB : B.freeSupport = [])
    (hk : k.freeSupport = []) (hD : D.freeSupport = []) (hm : m.freeSupport = []) (hd : d.freeSupport = []) :
    (ab_queue_m Ω cY Y v t E e B k D m d).FreeClosed := by
  simp -implicitDefEqProofs [ab_queue_m,Definitional.Formula.FreeClosed,hΩ,hcY,hY,hv,ht,hE,he,hB,hk,hD,hm,hd]

theorem ab_queue_sat_l (hE : Extensional M) {n} (ρ : Env M n)
    (Ω cY Y : Term n) (v : Fin 14 → Term n) (t E e B k D m d : Term n) :
    Formula.satisfies ρ (ab_queue_m Ω cY Y v t E e B k D m d) ↔
      Ab_queue_d I (Ω.eval ρ) (cY.eval ρ) (Y.eval ρ) (fun i => (v i).eval ρ)
        (t.eval ρ) (E.eval ρ) (e.eval ρ) (B.eval ρ) (k.eval ρ) (D.eval ρ) (m.eval ρ) (d.eval ρ) := by
  rw [ab_queue_read_l I hE]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.frame,h.birth,h.stage,h.cursor,h.bound,h.pick,h.task,h.done⟩⟩

/-- 吸收前实际服务的块：沿用旧块，或在旧块完成后服务恰好下一个编号。 -/
structure Ab_work_d (Ω : M.Domain) (v : Fin 14 → M.Domain) (t B e k D m d k' D' m' d' : M.Domain) : Prop where
  cursor : M.mem k' Ω
  bound : M.MemberSubset k' t
  pick : Ab_pick_d I Ω t B e k' D'
  task : Ab_task_d I Ω v D' m' d'
  active : M.mem (v 7) m'
  choice : (M.mem (v 7) m ∧ k' = k ∧ D' = D ∧ m' = m ∧ d' = d) ∨
    (v 7 = m ∧ M.SuccessorOf k' k)

set_predicate Ab_work_native_d / ab_work_m (Ω v:14 t B e k D m d k' D' m' d') in M using I satisfies ab_work_read_l :=
  ⟪k' ∈ Ω ∧ k' ⊆ t ∧ Ab_pick_d(Ω, t, B, e, k', D') ∧ ab_task_sat_l(Ω, v, D', m', d') ∧ v[7] ∈ m' ∧ ((v[7] ∈ m ∧ esp_eq(k', k) ∧ esp_eq(D', D) ∧ esp_eq(m', m) ∧ esp_eq(d', d)) ∨
    (esp_eq(v[7] ,m) ∧ ee_test_succ(k', k)))⟫

@[simp] theorem ab_work_closed_l {n} (Ω : Term n) (v : Fin 14 → Term n) (t B e k D m d k' D' m' d' : Term n)
    (hΩ : Ω.freeSupport = []) (hv : ∀ i, (v i).freeSupport = [])
    (ht : t.freeSupport = []) (hB : B.freeSupport = []) (he : e.freeSupport = []) (hk : k.freeSupport = [])
    (hD : D.freeSupport = []) (hm : m.freeSupport = []) (hd : d.freeSupport = []) (hk' : k'.freeSupport = [])
    (hD' : D'.freeSupport = []) (hm' : m'.freeSupport = []) (hd' : d'.freeSupport = []) :
    (ab_work_m Ω v t B e k D m d k' D' m' d').FreeClosed := by
  simp -implicitDefEqProofs [ab_work_m,Definitional.Formula.FreeClosed,hΩ,hv,ht,hB,he,hk,hD,hm,hd,hk',hD',hm',hd']

theorem ab_work_sat_l (hE : Extensional M) {n} (ρ : Env M n)
    (Ω : Term n) (v : Fin 14 → Term n) (t B e k D m d k' D' m' d' : Term n) :
    Formula.satisfies ρ (ab_work_m Ω v t B e k D m d k' D' m' d') ↔
      Ab_work_d I (Ω.eval ρ) (fun i => (v i).eval ρ) (t.eval ρ) (B.eval ρ) (e.eval ρ) (k.eval ρ)
        (D.eval ρ) (m.eval ρ) (d.eval ρ) (k'.eval ρ) (D'.eval ρ) (m'.eval ρ) (d'.eval ρ) := by
  rw [ab_work_read_l I hE]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.cursor,h.bound,h.pick,h.task,h.active,h.choice⟩⟩

variable (hZF : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP hZF)

/-- 首帧立即带上真实任务，并打包为二十二项背景集合记录。 -/
theorem Ab_frame_d.queue_zero_l {Ω cY Y o : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_frame_d J Ω cY Y v) (hΩ : M.IsOmega Ω) (empty : ∀ a, ¬ M.mem a o)
    (succ : M.SuccessorOf (v 7) o) :
    ∃ E e B D m d r, Ab_queue_d J Ω cY Y v o E e B o D m d ∧ M.mem (v 7) m ∧
      Rt_tuple_d (Fin.addCases (m := 14) (n := 8) v (fun i => [o,E,e,B,o,D,m,d].get i)) r := by
  obtain_dep ⟨t,E,e,B,empty',birth⟩ := h.birth_zero_l hZF hΩ
  have eq := hZF.1.eq_of_same_members t o (fun a => iff_of_false (empty' a) (empty a))
  subst t
  obtain_dep ⟨D,m,d,pick,task,active⟩ := h.scheduled_l hZF hΩ birth (fun _ hx => hx)
  obtain_dep ⟨r,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF)
    (Fin.addCases (m := 14) (n := 8) v (fun i => [o,E,e,B,o,D,m,d].get i))
  exact_pack ⟨E,e,B,D,m,d,r,⟨h,birth,succ,birth.history.natural,fun _ hx => hx,pick,task,
    fun eq => (KP.mem_irrefl_d (ZF.modelsKP hZF) m (eq ▸ active)).elim⟩,active,tuple⟩

/-- 当前状态总有下一项可服务；完成分支由已证明的严格游标余量支持。 -/
theorem Ab_queue_d.work_l {Ω cY Y t E e B k D m d : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_queue_d J Ω cY Y v t E e B k D m d) (hΩ : M.IsOmega Ω) :
    ∃ k' D' m' d', Ab_work_d J Ω v t B e k D m d k' D' m' d' := by
  classical
  by_cases done : v 7 = m
  · obtain_dep ⟨k',succ,hk'⟩ := hΩ.1.2 k h.cursor
    have kt := (h.done done).1
    have bound : M.MemberSubset k' t := by
      intro a ha
      rcases (succ a).mp ha with ak | eq
      · exact (hΩ.members_areOrdinals (ZF.modelsKP hZF) t h.birth.history.natural).transitive k kt a ak
      · exact (hZF.1.eq_of_same_members a k eq).symm ▸ kt
    obtain_dep ⟨D',m',d',pick,task,active⟩ := h.frame.scheduled_l hZF hΩ h.birth bound
    exact ⟨k',D',m',d',⟨hk',bound,pick,task,active,Or.inr ⟨done,succ⟩⟩⟩
  · have active : M.mem (v 7) m := by
      have on := hΩ.members_areOrdinals (ZF.modelsKP hZF) (v 7) h.frame.index
      have om := hΩ.members_areOrdinals (ZF.modelsKP hZF) m h.task.finite
      rcases on.trichotomy hZF.1 om (KP.difference_exists_d (ZF.modelsKP hZF))
          (KP.intersection_exists_d (ZF.modelsKP hZF) (v 7) m) with eq | nm | mn
      · exact (done (hZF.1.eq_of_same_members (v 7) m eq)).elim
      · exact nm
      · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) m (h.task.remaining m mn)).elim
    exact ⟨k,D,m,d,⟨h.cursor,h.bound,h.pick,h.task,active,Or.inl ⟨active,rfl,rfl,rfl,rfl⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 统一队列的实际总后继及原公式

工作选择、原根图、返回复合、滤子追加和出生表运输都记录在同一个转移公式中。
后继定理实际构造下一集合状态；不把无限运行、队列公平性或后继存在性当成输入。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

structure Ab_step_d (Ω : M.Domain) (v v' : Fin 14 → M.Domain)
    (t E e B k D m d E' B' k' D' m' d' j K x : M.Domain) : Prop where
  work : ∃ D₀ d₀, Ab_work_d I Ω v t B e k D m d k' D₀ m' d₀ ∧ Rd_entry_d D₀ D' j ∧ Rd_entry_d d₀ d' j
  map : Smap_d I Ω (v 0) (v' 0) (v 1) (v' 1) j
  square : It_comp_d j (v' 3) (v 3)
  stage : M.SuccessorOf (v' 7) (v 7)
  keep : M.IsRestrictionOf I (v 10) (v' 10) (v 7)
  last : Rd_entry_d (v 7) K (v' 10)
  alphabet : Rd_entry_d (v 4) (v' 4) j
  product : Rd_entry_d (v 5) (v' 5) j
  order : Rd_entry_d (v 6) (v' 6) j
  fixed : Rd_entry_d (v 8) (v 8) j
  points : ∀ q, M.mem q (v 8) → Rd_entry_d q q j
  family : Rd_entry_d E E' j
  table : ∀ p Z, Rd_entry_d p Z B' ↔ Td_depth_next_d Ω t B e j p Z
  real : v' 13 = x

set_predicate Ab_step_native_d / ab_step_m (Ω v:14 v':14 t E e B k D m d E' B' k' D' m' d' j K x) in M using I satisfies ab_step_read_l :=
  ⟪(∃ U u, ab_work_sat_l(Ω, v, t, B, e, k, D, m, d, k', U, m', u) ∧ esp_entry(U, D', j) ∧ esp_entry(u, d', j)) ∧
    smap_sat_l(Ω, v[0] , v'[0] , v[1] , v'[1] , j) ∧ It_comp_d(j, v'[3] , v[3]) ∧ ee_test_succ(v'[7] , v[7]) ∧
    er_frame_restrict(v[10] , v'[10] , v[7]) ∧ esp_entry(v[7] , K, v'[10]) ∧
    esp_entry(v[4] , v'[4] , j) ∧ esp_entry(v[5] , v'[5] , j) ∧ esp_entry(v[6] , v'[6] , j) ∧
    esp_entry(v[8] , v[8] , j) ∧ (∀ q, q ∈ v[8] → esp_entry(q, q, j)) ∧ esp_entry(E, E', j) ∧
    (∀ p Z, esp_entry(p, Z, B') ↔ Td_depth_next_d(Ω, t, B, e, j, p, Z)) ∧ esp_eq(v'[13] , x)⟫

@[simp] theorem ab_step_closed_l {n} (Ω : Term n) (v v' : Fin 14 → Term n)
    (t E e B k D m d E' B' k' D' m' d' j K x : Term n)
    (hΩ : Ω.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) (hv' : ∀ i, (v' i).freeSupport = [])
    (ht : t.freeSupport = []) (hE : E.freeSupport = []) (he : e.freeSupport = []) (hB : B.freeSupport = [])
    (hk : k.freeSupport = []) (hD : D.freeSupport = []) (hm : m.freeSupport = []) (hd : d.freeSupport = [])
    (hE' : E'.freeSupport = []) (hB' : B'.freeSupport = []) (hk' : k'.freeSupport = [])
    (hD' : D'.freeSupport = []) (hm' : m'.freeSupport = []) (hd' : d'.freeSupport = [])
    (hj : j.freeSupport = []) (hK : K.freeSupport = []) (hx : x.freeSupport = []) :
    (ab_step_m Ω v v' t E e B k D m d E' B' k' D' m' d' j K x).FreeClosed := by
  simp -implicitDefEqProofs [hΩ, hv, hv', ht, hE, he, hB, hk, hD, hm, hd, hE', hB', hk', hD', hm', hd', hj, hK, hx]

theorem ab_step_sat_l (hE : Extensional M) {n} (ρ : Env M n) (Ω : Term n) (v v' : Fin 14 → Term n)
    (t E e B k D m d E' B' k' D' m' d' j K x : Term n) :
    Formula.satisfies ρ (ab_step_m Ω v v' t E e B k D m d E' B' k' D' m' d' j K x) ↔
      Ab_step_d I (Ω.eval ρ) (fun i => (v i).eval ρ) (fun i => (v' i).eval ρ)
        (t.eval ρ) (E.eval ρ) (e.eval ρ) (B.eval ρ) (k.eval ρ) (D.eval ρ) (m.eval ρ) (d.eval ρ)
        (E'.eval ρ) (B'.eval ρ) (k'.eval ρ) (D'.eval ρ) (m'.eval ρ) (d'.eval ρ) (j.eval ρ) (K.eval ρ) (x.eval ρ) := by
  rw [ab_step_read_l I hE]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩,
    fun h => ⟨h.work,h.map,h.square,h.stage,h.keep,h.last,h.alphabet,h.product,h.order,h.fixed,h.points,h.family,h.table,h.real⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 对每个实际状态和指定实数，总能构造保持全部队列不变量的实际后继。 -/
theorem Ab_queue_d.step_l {Ω cY Y S θ t E e B k D m d x : M.Domain} {v : Fin 14 → M.Domain}
    (h : Ab_queue_d I Ω cY Y v t E e B k D m d) (hΩ : M.IsOmega Ω)
    (rank : V_d I θ Y) (target : Smem_d I cY Y S) (fx : Fn0_d Ω Ω x) :
    ∃ r : M.Domain, ∃ v' : Fin 14 → M.Domain, ∃ E' e' B' k' D' m' d' j K,
      Ab_queue_d I Ω cY Y v' (v 7) E' e' B' k' D' m' d' ∧
      Ab_step_d I Ω v v' t E e B k D m d E' B' k' D' m' d' j K x ∧
      Rt_tuple_d (Fin.addCases (m := 14) (n := 8) v' (fun i => [v 7,E',e',B',k',D',m',d'].get i)) r ∧
      Ab_round_d hZF Ω (v 0) (v' 0) (v' 1) (v' 2) j := by
  obtain_dep ⟨k',D₀,m',d₀,work⟩ := h.work_l hZF hΩ
  obtain_dep ⟨_,v',j,K,D',d',E',e',B',_,frame,map,square,stage,keep,last,alphabet,product,order,
      fixed,points,denseImage,conditionImage,task,done,real,birth,family,table,pick,available,round⟩ :=
    h.frame.next_scheduled_l hZFC hΩ rank target h.birth h.stage work.cursor work.bound work.pick work.task work.active fx
  have bound := (hΩ.members_areOrdinals (ZF.modelsKP hZF) (v 7) h.frame.index).transitive k' available
  have queue : Ab_queue_d I Ω cY Y v' (v 7) E' e' B' k' D' m' d' :=
    ⟨frame,birth,stage,work.cursor,bound,pick,task,fun eq => ⟨available,done eq⟩⟩
  obtain_dep ⟨r,tuple⟩ := rt_tuple_exists_l (ZF.modelsKP hZF)
    (Fin.addCases (m := 14) (n := 8) v' (fun i => [v 7,E',e',B',k',D',m',d'].get i))
  exact_pack ⟨r,v',E',e',B',k',D',m',d',j,K,queue,
    ⟨⟨D₀,d₀,work,denseImage,conditionImage⟩,map,square,stage,keep,last,alphabet,product,order,
      fixed,points,family,table,real⟩,tuple,round⟩

end YesMetaZFC.SetTheory.LargeCardinal
