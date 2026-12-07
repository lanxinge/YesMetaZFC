import YesMetaZFC.SetTheory.Stationary.CountableSharp
import YesMetaZFC.SetTheory.Stationary.CountableBoundedCollapse

/-! # 低塔短层蓝图进入实际外层坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Ideal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 在指定的短正则高度上，使用原正规测度及原蓝图构造 SH31 证书。 -/
theorem cr_sharp_short_l {b w r t S X c H g R J d U δ μ : M.Domain}
    (rank : V_d I₀ t b) (within : M.MemberSubset X b) (level : Ja_value_d S t X) (tc : Tc_d (M := M) r S)
    (src : Smem_d I₀ c X R) (space : Baire_d I₀ w r) (hδ : M.mem δ t) (above : M.mem w δ)
    (reg : M.IsRegularCardinal I₀ δ) (hμ : M.mem μ δ) (small : M.CardinalLessOrEqual I₀ r μ)
    (measure : Nm_measure_d t U) (large : M.mem H U) (ready : Ep_ready_d I₀ w t c X r r H)
    (en : M.IsSetBijectionFromTo I₀ g t H) (inc : M.IsIncreasingOrdinalSequence I₀ g t)
    (tasks : Cr_task_domain_d I₀ w r J) (bp : Bp_set_d I₀ w c X r r H J d) (ind : Mc_indiscernible_d I₀ w c X r r H)
    {hwX : M.mem w X} {hrX : M.mem r X} {nx : Nonempty {p // M.mem p X}} (zX : (rt_model_l X nx).Models ZF)
    (nspace : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,hwX⟩ : (rt_model_l X nx).Domain) ⟨r,hrX⟩)
    (code : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨r,hrX⟩ : (rt_model_l X nx).Domain) x)
    (sX : (rt_model_l X nx).Domain) (sXS : sX.val = S) (all : ∀ x, La_d sX x)
    (std : Omega_std_d w) : Cr_sharp_club_d Z₀ w r δ d := by
  let kp := ZF.modelsKP Z₀
  have ot := inc.1.1.1
  have ord := ja_ordinal_subset_l (ZF.models_kpi_l Z₀) tc.1 ot level
  have tr := ja_transitive_l S (ZF.models_kpi_l Z₀) tc.1 level
  have base : M.MemberSubset r X := fun z hz => ja_seed_l S (ZF.models_kpi_l Z₀) level z (tc.1 r tc.2.1 z hz)
  have top ht := KP.mem_irrefl_d kp t (ZF.v_ordinal_height_l Z₀ rank ot (within t ht))
  obtain_dep ⟨K,height⟩ := ep_height_l Z₀ space.1 ot above reg (ot.transitive δ hδ)
    hμ small src tr ord top base hrX measure large ready en inc
  obtain_dep ⟨C,Q,T,P,L,J',A,F,family⟩ := mc_family_exists_l Z₀ space.1 t c X r r
  have eq := Cr_task_domain_d.unique_l Z₀.1 tasks
    (show Cr_task_domain_d I₀ w r J' from ⟨C,Q,L,family.codes,family.params,family.labels,family.domain⟩)
  subst J'
  obtain_dep ⟨_,_,_,_,_,weak⟩ := wsk_exists_l I₀ Z₀ space.1 c hrX
  have real x (hx : M.mem x r) := fn0_of_function_l kp ((space.2 x).mp hx)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,C',_,_,e,_,_,_,_,lev,_,_,_,bij,normal,club,_,c',R',src',bp',ind',_⟩ :=
    height.relative_collapse_l Z₀ level tc ot space.1 real src weak family bp ind en.1.1 (measure.ultra.1.1 H large)
      ((ot.mem hδ).transitive w above) hwX zX nspace code sX sXS all std
  obtain_dep ⟨u,hu⟩ := ZF.exists_identityBijection Z₀ I₀ w
  have ne : ∃ x, M.mem x r := ⟨u,(space.2 u).mpr hu.1.1⟩
  exact_pack ⟨K,e,S,C',c',R',J,space.1,above,tc,real,ne,lev,src',tasks,club,bij.1.1,normal.1,bp',ind'⟩

/-- 源蓝图的完整证书在地面任意合格短高度仍给出同一个集合。 -/
theorem cr_baire_source_short_l {ω m W B S X c R H J d f U δ μ : M.Domain}
    (rank : V_d I₀ m W) (meas : Measurable_d I₀ m) (hb : Baire_d I₀ ω B)
    (hS : M.mem S W) (tc : Tc_d B S) (level : Ja_value_d S m X)
    (src : Smem_d I₀ c X R) (tasks : Cr_task_domain_d I₀ ω B J)
    (bp : Bp_set_d I₀ ω c X B B H J d) (ind : Mc_indiscernible_d I₀ ω c X B B H)
    (ready : Ep_ready_d I₀ ω m c X B B H) (en : M.IsSetBijectionFromTo I₀ f m H)
    (inc : M.IsIncreasingOrdinalSequence I₀ f m) (measure : Nm_measure_d m U) (large : M.mem H U)
    (std : Omega_std_d ω) (δm : M.mem δ m) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal I₀ δ) (μδ : M.mem μ δ) (small : M.CardinalLessOrEqual I₀ B μ) :
    Cr_sharp_club_d Z₀ ω B δ d := by
  obtain_dep ⟨_,above,regular,strong,_⟩ := measurable_fully_jonsson_l hZFC hb.1 meas
  let kp := ZF.modelsKP Z₀
  let kpi := ZF.models_kpi_l Z₀
  have trW := v_transitive_l I₀ rank
  have wW := ZF.v_ordinal_mem_l I₀ Z₀ rank above
  let nw : Nonempty {x // M.mem x W} := ⟨⟨ω,wW⟩⟩
  obtain_dep ⟨_,_,source,theory⟩ := zc_inaccessible_l hZFC hb.1 above regular strong rank
  have zW := ZFC.models_zf_l (theory.membership_l I₀ Z₀ hb.1 source nw)
  have cut x : M.mem x m ↔ M.mem x W ∧ M.IsOrdinal x :=
    ⟨fun hx => ⟨ZF.v_ordinal_mem_l I₀ Z₀ rank hx,meas.1.1.mem hx⟩,
      fun h => ZF.v_ordinal_height_l Z₀ rank h.2 h.1⟩
  obtain_dep ⟨nx,zX,sX,sS,all⟩ := ja_level_zf_l Z₀ trW nw zW ⟨S,hS⟩ tc.1 meas.1.1 cut level
  have within := (ja_level_class_l Z₀ trW nw zW (⟨S,hS⟩ : (rt_model_l W nw).Domain) meas.1.1 cut level).1
  have hwX := ja_ordinal_subset_l kpi tc.1 meas.1.1 level ω above
  have hrX := ja_seed_l S kpi level B tc.2.1
  have sp := ja_rt_op_l Z₀ hb.1 (fun x _ => hb.2 x) tc (ja_transitive_l S kpi tc.1 level)
    nx zX hwX hrX sX sS all
  exact cr_sharp_short_l hZFC rank within level tc src hb δm wδ reg μδ small measure large ready en inc
    tasks bp ind zX sp.1 sp.2 sX sS all std

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 从原始低塔极限的短项坍塌得到同一个 B_N 的外层短层见证。
    只需把种子、短序数和实际 club 枚举放进秩段；其余蓝图资料由原公式在秩段内重建。 -/
theorem cr_sharp_tower_l (zE : E.Models ZF) {e : M.Domain → E.Domain} {q j f D w₀ A BN : E.Domain}
    {b t w r δ d : (N).Domain} (rel : Cr_rank_iso_d hZFC h e q j f D b) (trD : E.TransitiveSet D)
    (rank : V_d I t b) (lim : (N).IsLimitOrdinal t) (hδ : (N).mem δ t)
    (wc : Cr_rank_copy_d hZFC h e q j f w w₀) (rc : Cr_rank_copy_d hZFC h e q j f r A)
    (dc : Cr_rank_copy_d hZFC h e q j f d BN)
    {nb : Nonempty {x // (N).mem x b}} (zb : (rt_model_l b nb).Models ZF)
    {H g : (N).Domain} (short : Cr_sharp_at_d NZ w r δ d H g) :
    ∃ α H₀ g₀, Cr_rank_copy_d hZFC h e q j f δ α ∧
      Cr_rank_copy_d hZFC h e q j f H H₀ ∧ Cr_rank_copy_d hZFC h e q j f g g₀ ∧
      Cr_sharp_at_d zE w₀ A α BN H₀ g₀ := by
  classical
  let kp := ZF.modelsKP NZ
  obtain_dep ⟨S,X,c,R,J,hw,above,tc,reals,ne,lev,src,tasks,hH,en,inc,bp,ind⟩ := short
  have trb := v_transitive_l I rank
  have wb := (rel.left w).mpr ⟨w₀,wc⟩
  have rb := (rel.left r).mpr ⟨A,rc⟩
  have δb := ZF.v_ordinal_mem_l I NZ rank hδ
  have Hb := v_subset_mem_l I rank δb hH.1.1
  obtain_dep ⟨B,prod⟩ := ZF.exists_cartesianProduct NZ I δ H
  have gb := v_subset_mem_l I rank (ZF.v_product_mem_l I NZ rank lim δb Hb prod) (by
    intro p hp
    obtain_dep ⟨i,u,pair⟩ := en.1.1 p hp
    let v : Rd_entry_d i u g := ⟨p,pair,hp⟩
    exact (prod p).mpr ⟨i,en.input_mem_of_pairMember v,u,en.output_mem_of_pairMember v,pair⟩)
  let B := rt_model_l b nb
  let v : B.Domain → (N).Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf (a : B.Domain) x : (N).mem x (v a) ↔ ∃ y : B.Domain, B.mem y a ∧ v y = x :=
    ⟨fun hx => ⟨⟨x,trb a.val a.property x hx⟩,hx,rfl⟩,fun ⟨y,hy,eq⟩ => eq ▸ hy⟩
  let w' : B.Domain := ⟨w,wb⟩
  let r' : B.Domain := ⟨r,rb⟩
  let δ' : B.Domain := ⟨δ,δb⟩
  let H' : B.Domain := ⟨H,Hb⟩
  let g' : B.Domain := ⟨g,gb⟩
  have fn (x : B.Domain) (hx : B.mem x r') : Fn0_d (M := B) w' w' x := by
    let ρ : Env B 3 := ⟨fun i => [w',w',x].get i,fun _ => w'⟩
    exact (fn0_sat_l zb.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((rt_model_delta_l trb nb (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).mpr
        ((fn0_sat_l NZ.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr (reals x.val hx)))
  have ne' : ∃ x, B.mem x r' := ne.elim fun x hx => ⟨⟨x,trb r rb x hx⟩,hx⟩
  obtain_dep ⟨d',cert,eq⟩ := cr_sharp_reflect_l zb NZ v vi vf (ω := w') (A := r') (δ := δ') (H := H') (g := g')
    (rt_omega_l trb nb NZ.1 w' hw) hw above (rt_ordinal_l trb nb δ' inc.1.1.1) fn ne'
    tc lev src tasks hH en inc bp ind
  let k (a : B.Domain) : E.Domain := Classical.choose ((rel.left a.val).mp a.property)
  have value (a : B.Domain) : Cr_rank_copy_d hZFC h e q j f a.val (k a) :=
    Classical.choose_spec ((rel.left a.val).mp a.property)
  have ki : Function.Injective k := fun x y eq => Subtype.ext ((rel.compare _ _ _ _ (value x) (value y)).1.mpr eq)
  have kf (a : B.Domain) x : E.mem x (k a) ↔ ∃ y : B.Domain, B.mem y a ∧ k y = x := by
    constructor
    · intro mx
      obtain_dep ⟨p,px⟩ := (rel.right x).mp (trD (k a) ((rel.right (k a)).mpr ⟨a.val,value a⟩) x mx)
      let p' : B.Domain := ⟨p,(rel.left p).mpr ⟨x,px⟩⟩
      exact ⟨p',(rel.compare _ _ _ _ px (value a)).2.mpr mx,(rel.compare _ _ _ _ (value p') px).1.mp rfl⟩
    · rintro ⟨y,ya,rfl⟩
      exact (rel.compare _ _ _ _ (value y) (value a)).2.mp ya
  have wEq := (rel.compare _ _ _ _ (value w') wc).1.mp rfl
  have rEq := (rel.compare _ _ _ _ (value r') rc).1.mp rfl
  have dEq := (rel.compare _ _ _ _ (value d') dc).1.mp eq
  exact_pack ⟨k δ',k H',k g',value δ',value H',value g',
    wEq ▸ rEq ▸ dEq ▸ Cr_sharp_at_d.image_l zb zE k ki kf cert⟩

universe u₁
variable {F : Structure.{u₁}}

/-- 左侧在共同模型中重建原短层与原蓝图，club 和枚举为原 SH31 证书的实际值。 -/
theorem cr_sharp_left_model_l (zE : E.Models ZF) (zF : F.Models ZF)
    {e : M.Domain → E.Domain} {q j f D w₀ A BN : E.Domain} {b t w r δ d : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (trD : E.TransitiveSet D) (rank : V_d I t b)
    (lim : (N).IsLimitOrdinal t) (hδ : (N).mem δ t)
    (wc : Cr_rank_copy_d hZFC h e q j f w w₀) (rc : Cr_rank_copy_d hZFC h e q j f r A)
    (dc : Cr_rank_copy_d hZFC h e q j f d BN)
    {nb : Nonempty {p // (N).mem p b}} (zb : (rt_model_l b nb).Models ZF)
    {H g : (N).Domain} (short : Cr_sharp_at_d NZ w r δ d H g)
    (l : E.Domain → F.Domain) (li : Function.Injective l)
    (lf : ∀ a x, F.mem x (l a) ↔ ∃ b, E.mem b a ∧ l b = x)
    {T : F.Domain} (trT : F.TransitiveSet T) (dT : F.MemberSubset (l D) T)
    {nt : Nonempty {x // F.mem x T}} (zt : (rt_model_l T nt).Models ZF) :
    ∃ α H₀ g₀, Cr_rank_copy_d hZFC h e q j f δ α ∧
      Cr_rank_copy_d hZFC h e q j f H H₀ ∧ Cr_rank_copy_d hZFC h e q j f g g₀ ∧
      Cr_sharp_at_d zE w₀ A α BN H₀ g₀ ∧
      ∃ (hw : F.mem (l w₀) T) (ha : F.mem (l A) T) (hα : F.mem (l α) T)
        (hB : F.mem (l BN) T) (hH : F.mem (l H₀) T) (hg : F.mem (l g₀) T),
        Cr_sharp_at_d zt ⟨l w₀,hw⟩ ⟨l A,ha⟩ ⟨l α,hα⟩ ⟨l BN,hB⟩ ⟨l H₀,hH⟩ ⟨l g₀,hg⟩ := by
  obtain_dep ⟨α,H₀,g₀,αc,Hc,gc,left⟩ := cr_sharp_tower_l hZFC h zE rel trD rank lim hδ wc rc dc zb short
  have enter {x : E.Domain} (hx : E.mem x D) : F.mem (l x) T := dT _ ((image_member_l l li lf).mpr hx)
  have hw := enter ((rel.right w₀).mpr ⟨w,wc⟩)
  have ha := enter ((rel.right A).mpr ⟨r,rc⟩)
  have hα := enter ((rel.right α).mpr ⟨δ,αc⟩)
  have hB := enter ((rel.right BN).mpr ⟨d,dc⟩)
  have hH := enter ((rel.right H₀).mpr ⟨H,Hc⟩)
  have hg := enter ((rel.right g₀).mpr ⟨g,gc⟩)
  obtain_dep ⟨B,eq,cert⟩ := (Cr_sharp_at_d.image_l zE zF l li lf left).in_transitive_l zF trT zt hw ha hα hH hg
  have eB : B = ⟨l BN,hB⟩ := Subtype.ext eq
  exact_pack ⟨α,H₀,g₀,αc,Hc,gc,left,hw,ha,hα,hB,hH,hg,eB ▸ cert⟩

end YesMetaZFC.SetTheory.Stationary
