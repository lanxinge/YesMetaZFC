import YesMetaZFC.Model.Forcing.Collapse.QueryProgram
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.SetTheory.Ord.IncreasingCover
import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.Homogeneous.HOD
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound
import YesMetaZFC.Model.Forcing.Collapse.ProductBaire
import YesMetaZFC.Model.Forcing.Order.QueryAttempt
import YesMetaZFC.Model.SetTheory.Images.BinaryImage
import YesMetaZFC.Tactic.Witness.Let
open scoped YesMetaZFC.Tactic.Slim

/-! # 指定阶段的实数集解释及单调性

单个规范阶段名字恰好包含拥有该阶段名字的全部实数。名字补长保持原
全泛型解释，故阶段实数集随内部自然数增长；不改变任何前缀泛型。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private theoremₛ check_map_ordinals_of_gval_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z b : M.Domain} (O : Cond_order_d M B R z) {G : M.Domain → Prop}
    (generic : Generic_d M B R z G) (hb : G b)
    (j : M.Domain → (extension_l M hZF B R z G).Domain) (ground : ∀ a, Gval_d M B R z G a (j a)) :
    (∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) ∧
      (∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) ∧
      Function.Injective j ∧
      ∀ y, (extension_l M hZF B R z G).IsOrdinal y ↔ ∃ α, M.IsOrdinal α ∧ j α = y := by
  haveₛ⟨j₀,checks,full,inj,ordinals⟩ := check_map_ordinals_l via []
  have same : j₀ = j := funext fun a => (gval_check_map_l O hZF generic hb j₀ checks a (j a)).mp (ground a)
  exact same ▸ ⟨checks,full,inj,ordinals⟩

private theoremₛ check_map_of_gval_l {M} (hZF) {B R z b} (O)
    {G} (generic hb j ground) :
    (∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) ∧
      (∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) ∧
      Function.Injective j :=
  let ⟨c,f,i,_⟩ := check_map_ordinals_of_gval_l hZF O generic hb j ground; ⟨c,f,i⟩

private theoremₛ check_map_gval_l {M} (hZF) {B R z} (O)
    {G} (generic j ground) :
    (∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) ∧
      Function.Injective j := by
  haveₛ⟨_,hb⟩ := generic.inhabited
  exact (fillₛ check_map_of_gval_l via []).2

private theoremₛ stage_top_mem_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω A P R W n C S b : M.Domain} (hw : M.IsOmega ω) (hfa : M.IsSetFunctionFromTo I A ω W)
    (product : Fp_product_d hZF ω A P R) (stage : Fp_stage_d hZF ω A n C S b) (hn : M.mem n ω)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) :
    M.mem b C ∧ G b := by
  have small := (stage.stage.extension_l hZF product hw hn hfa generic).1
  obtainₛ p from small.inhabited
  exact small.upward p b hp stage.member (stage.top p (small.proper p hp).1)

private theoremₛ stage_check_qval_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω A P R n C S b q τ : M.Domain} (product stage hn) (nt : Name_d M C τ)
    (check : Check_d M b q τ) {G : M.Domain → Prop} (generic hb) (j : M.Domain → (extension_l M hZF P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (j a)) :
    Qval_d M P R P G τ (j q) := by
  have cP : M.MemberSubset C P := fun a ha => ((stage.stage.product_read_l hZF product hn).1 a).mp ha |>.1
  haveₛ⟨v,vt⟩ := name_value_l (R := R) (z := P) (U := G) (name_conditions_mono_l cP nt)
  exact ((show Gval_d M P R P G q v from ⟨b,τ,hb,check,vt⟩).unique_l (product.order_l hZF) hZF generic (ground q)) ▸ vt

private theoremₛ product_empty_top_mem_l {M} (hZF) {ω A P R o}
    (hw product) (empty : ∀ x, ¬ M.mem x o) {G} (generic) :
    M.mem o P ∧ G o := by
  haveₛ⟨ho,top⟩ := product.empty_top_l hZF hw empty
  obtainₛ p from generic.inhabited
  exact ⟨ho, generic.upward p o hp ho (top p (generic.proper p hp).1)⟩

theoremₛ Rn_d.product_value_l {ω A P R W n C S b r : M.Domain}
    (hw) (fa : M.IsSetFunctionFromTo I A ω W) (product stage hn) (name : Rn_d I C S b ω r)
    {G : M.Domain → Prop} (generic j ground)
    {Y : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G r Y) :
    ∀ x, x ∈ Y ↔ Fn0_d (j ω) (j ω) x ∧ ∃ τ, Name_d M C τ ∧ Qval_d M P R P G τ x := by
  let E := extension_l M hZF P R P G
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  let D := extension_l M hZF C S C H
  haveₛ⟨small,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have hD : D.Models ZF := by balance [preserves_zf_l, stage.stage.order_l]
  have hE : E.Models ZF := by balance [preserves_zf_l, product.order_l]
  haveₛ hb := stage_top_mem_l via []
  haveₛ⟨_,_,_,data⟩ := name
  haveₛ⟨k,groundK,B,vB,reals⟩ := data.value_l hZF (stage.stage.order_l hZF) small hb
  have commute a : e (k a) = j a := (base a (k a) (groundK a)).unique_l (product.order_l hZF) hZF generic (ground a)
  have eB : e B = Y := by balance [qval_unique_l, keep]
  have function (x : D.Domain) : Fn0_d (k ω) (k ω) x ↔ Fn0_d (j ω) (j ω) (e x) :=
    by simpa only [commute] using (by transferₛ via e using [hD.1] : Fn0_d (k ω) (k ω) x ↔ Fn0_d (e (k ω)) (e (k ω)) (e x))
  exact fun x => ⟨fun hx => by
    haveₛ⟨y,hy,eq⟩ := (ef B x).mp (eB.symm ▸ hx)
    haveₛ⟨τ,nt,vy⟩ := value_name_l y
    balance via [] ,
   fun ⟨fn,τ,nt,vx⟩ => by
    haveₛ⟨y,vy⟩ := name_value_l (R := S) (z := C) (U := H) nt
    have eq : e y = x := qval_unique_l (keep y τ vy) vx
    exact eB ▸ (ef B x).mpr ⟨y,(reals y).mpr ((function y).mpr (eq.symm ▸ fn)),eq⟩⟩

theoremₛ Rp_part_d.monotone_l {ω A P R W n m r s : M.Domain}
    (hw fa product hn) (hm : M.mem m ω) (sub : M.MemberSubset n m)
    (left : Rp_part_d hZF ω A n r) (right : Rp_part_d hZF ω A m s)
    {G : M.Domain → Prop} (generic j ground)
    {Y Z : (extension_l M hZF P R P G).Domain}
    (vy : Qval_d M P R P G r Y) (vz : Qval_d M P R P G s Z) : ∀ x, x ∈ Y → x ∈ Z := by
  haveₛ⟨C,S,b,stage,rn⟩ := left
  haveₛ⟨D,T,d,later,sn⟩ := right
  intro x hx
  haveₛ⟨fn,τ,nt,vx⟩ := (fillₛ rn.product_value_l via [x]).mp hx
  haveₛ⟨σ,ns,value⟩ := stage.stage.name_extend_l hZF hw hn hm fa product later.stage sub generic nt vx
  exact (fillₛ sn.product_value_l via [x]).mpr ⟨fn,σ,ns,value⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原泛型扩张中的实际阶段实数集序列

地模型的规范阶段名字函数经逐坐标名字装配，得到扩张内的一张集合函数图。
其各项是原前缀实数集，递增且并为原规范实数并。内部有限归纳可直接以
此图为集合参数，无需把外部阶段谓词放入分离模式。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Rp_name_d.stages_l {ω A P R W r : M.Domain}
    (name : Rp_name_d hZF ω A P r) (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d hZF ω A P R)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (j : M.Domain → (extension_l M hZF P R P G).Domain) (ground : ∀ a, Gval_d M P R P G a (j a))
    {Z : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G r Z) :
    let E := extension_l M hZF P R P G
    ∃ V F : E.Domain, Fn0_d (j ω) V F ∧
      (∀ n Y, Entry_d E (j n) Y F ↔ M.mem n ω ∧ ∃ s, Rp_part_d hZF ω A n s ∧ Qval_d M P R P G s Y) ∧
      (∀ x, x ∈ Z ↔ ∃ n, n ∈ j ω ∧ ∃ Y, Entry_d E n Y F ∧ x ∈ Y) ∧
      ∀ n m Y T, n ∈ j ω → m ∈ j ω → (∀ a, a ∈ n → a ∈ m) →
        Entry_d E n Y F → Entry_d E m T F → ∀ x, x ∈ Y → x ∈ T := by
  dsimp only
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  haveₛ⟨D,f,ff,entries,_⟩ := rp_parts_l via [fa]
  have names n s (hn : M.mem n ω) (part : Rp_part_d hZF ω A n s) : Name_d M P s := by
    haveₛ⟨C,S,b,stage,_,_,_,data⟩ := part
    exact name_conditions_mono_l
      (fun p hp => ((stage.stage.product_read_l hZF product hn).1 p).mp hp |>.1) data.name
  obtainₛ p from generic.inhabited
  have hpP := (generic.proper p hp).1
  haveₛ⟨checks,full,inj⟩ := check_map_of_gval_l via []
  haveₛ⟨t,nt⟩ := nseq_exists_l M hZF hpP ff
    (fun n s ns => names n s ((entries n s).mp ns).1 ((entries n s).mp ns).2)
  haveₛ⟨F,vF⟩ := name_value_l (R := R) (z := P) (U := G) nt.1
  haveₛ⟨rel,read⟩ := nseq_value_l via []
  have total a (ha : a ∈ j ω) : ∃ Y, Entry_d E a Y F := by
    obtain ⟨n,hn,rfl⟩ := (full ω a).mp ha
    chaseₛ [ff] at n as ⟨s,_,ns⟩
    haveₛ⟨Y,vY⟩ := name_value_l (R := R) (z := P) (U := G) (names n s hn ((entries n s).mp ns).2)
    exact ⟨Y,(read (j n) Y).mpr ⟨n,s,ns,rfl,vY⟩⟩
  have bound a Y (ay : Entry_d E a Y F) : a ∈ j ω := by
    haveₛ⟨n,s,ns,rfl,_⟩ := (read a Y).mp ay
    balance [Iff.mpr, image_member_l, ff.input_mem_of_pairMember]
  have unique a Y T (ay : Entry_d E a Y F) (at' : Entry_d E a T F) : Y = T := by
    haveₛ⟨n,s,ns,en,vs⟩ := (read a Y).mp ay
    haveₛ⟨m,t,mt,em,vt⟩ := (read a T).mp at'
    cases inj (en.trans em.symm); cases ff.1.2 n s t ns mt
    balance [qval_unique_l]
  have function : E.IsSetFunction (kp_pair_l (ZF.modelsKP hE)) F := ⟨rel,unique⟩
  have domain : E.IsDomainOf (kp_pair_l (ZF.modelsKP hE)) (j ω) F := fun a => ⟨total a,fun ⟨Y,ay⟩ => bound a Y ay⟩
  letₛ V := ⟪ranₛ(F)⟫ with range
  have fn : Fn0_d (j ω) V F := fn0_of_function_l (ZF.modelsKP hE) ⟨function,domain,fun a ha => by
    haveₛ⟨Y,ay⟩ := total a ha; exact ⟨Y,(range Y).mpr ⟨a,ay⟩,ay⟩⟩
  have stages n Y : Entry_d E (j n) Y F ↔ M.mem n ω ∧ ∃ s, Rp_part_d hZF ω A n s ∧ Qval_d M P R P G s Y :=
    ⟨fun h => by haveₛ⟨m,s,ms,eq,vs⟩ := (read (j n) Y).mp h; cases inj eq; exact ⟨((entries n s).mp ms).1,s,((entries n s).mp ms).2,vs⟩,
     fun ⟨hn,s,part,vs⟩ => (read (j n) Y).mpr ⟨n,s,(entries n s).mpr ⟨hn,part⟩,rfl,vs⟩⟩
  refine_pack ⟨V,F,fn,stages,(fun x => ⟨fun hx => ?_,fun ⟨a,ha,Y,ay,xy⟩ => ?_⟩),
    fun a b Y T ha hb sub ay bt x hx => ?_⟩
  · haveₛ⟨τ,q,⟨v,pair,vr⟩,gq,vx⟩ := (qval_mem_l O hZF generic value).mp hx
    haveₛ⟨n,s,hn,part,vs⟩ := (name.members v).mp vr
    haveₛ⟨Y,vY⟩ := name_value_l (R := R) (z := P) (U := G) (names n s hn part)
    exact ⟨j n,(image_member_l j inj full).mpr hn,Y,(stages n Y).mpr ⟨hn,s,part,vY⟩,
      (qval_mem_l O hZF generic vY).mpr ⟨τ,q,⟨v,pair,vs⟩,gq,vx⟩⟩
  · obtain ⟨n,hn,rfl⟩ := (full ω a).mp ha
    haveₛ⟨_,s,part,vY⟩ := (stages n Y).mp ay
    haveₛ⟨τ,q,⟨v,pair,vs⟩,gq,vx⟩ := (qval_mem_l O hZF generic vY).mp xy
    exact (qval_mem_l O hZF generic value).mpr ⟨τ,q,⟨v,pair,(name.members v).mpr ⟨n,s,hn,part,vs⟩⟩,gq,vx⟩
  · obtain ⟨n,hn,rfl⟩ := (full ω a).mp ha
    obtain ⟨m,hm,rfl⟩ := (full ω b).mp hb
    haveₛ⟨_,s,left,vs⟩ := (stages n Y).mp ay
    haveₛ⟨_,t,right,vt⟩ := (stages m T).mp bt
    exact left.monotone_l hZF hw fa product hn hm
      (fun a ha => (image_member_l j inj full).mp (sub (j a) ((image_member_l j inj full).mpr ha)))
      right generic j ground vs vt x hx

end YesMetaZFC.Model.Forcing.Internal

/-! ## 全部内部有限实数参数列的共同前缀名字

实际阶段实数集序列给出内部有限列的统一阶段界。整列取值落在该阶段
实数集的像中，成员满嵌入的有限列反射遂把参数列整体回收到该前缀扩张，
再取其真实名字。内部长度无需外部标准。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

slotsₛ Rp_name_d.stages_l [name, hw, fa, product, generic, j, ground, value]
theoremₛ Rp_name_d.sequence_prefix_l .. (name hw fa product)
    {G} (generic j ground) {Z k s} (value) (hk : k ∈ j ω) (seq : Fn0_d k Z s) :
    ∃ n C S b τ, M.mem n ω ∧ Fp_stage_d hZF ω A n C S b ∧ Name_d M C τ ∧ Qval_d M P R P G τ s := by
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  haveₛ⟨jf,ji⟩ := check_map_gval_l via []
  have omega : E.IsOmega (j ω) := by balance [image_omega_kp_l, ZF.modelsKP]
  haveₛ⟨V,F,fn,stages,union,mono⟩ := name.stages_l via []
  haveₛ⟨a,ha,Y,ay,cover⟩ := increasing_finite_cover_l hE omega fn (fun x hx => (union x).mp hx) mono hk seq
  obtain ⟨n,hn,rfl⟩ := (jf ω a).mp ha
  haveₛ⟨_,u,⟨C,S,b,stage,D₀,t,W₀,data⟩,vu⟩ := (stages n Y).mp ay
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  let D := extension_l M hZF C S C H
  haveₛ⟨small,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have hD : D.Models ZF := by balance [preserves_zf_l, stage.stage.order_l]
  have hE : E.Models ZF := by balance [preserves_zf_l, product.order_l]
  haveₛ hb := stage_top_mem_l via []
  haveₛ⟨l,groundL,B,vB,_⟩ := data.value_l hZF (stage.stage.order_l hZF) small hb
  have eB : e B = Y := qval_unique_l (keep B u vB) vu
  have commute a : e (l a) = j a := (base a (l a) (groundL a)).unique_l O hZF generic (ground a)
  haveₛ⟨lf,li⟩ := check_map_gval_l via [stage.stage.order_l hZF]
  have omegaD : D.IsOmega (l ω) := by balance [image_omega_kp_l, ZF.modelsKP]
  have fs := fn0_function_l (ZF.modelsKP hE) seq
  have bounded : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hE)) s k (e B) :=
    ⟨fs.1,fs.2.1,fun i hi => by haveₛ⟨x,_,ix⟩ := seq.2.1 i hi; exact ⟨x,eB.symm ▸ cover i x hi ix,ix⟩⟩
  haveₛ⟨_,s₀,_,_,_,eq⟩ := image_finite_function_pull_l hD hE e ei ef omegaD
    (by simpa only [commute] using omega) (by simpa only [commute] using hk) bounded
  haveₛ⟨τ,nt,vt⟩ := value_name_l s₀
  exact_pack ⟨n,C,S,b,τ,hn,stage,nt,eq ▸ keep s₀ τ vt⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 固定前缀泛型后的尾部全局判定

原前缀泛型命中实际定义的判定集。前缀中的加强否定经尾部消去反射为
全乘积力迫否定，所得同一个判定对全部延伸此前缀的尾部泛型同时有效。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_sym_name_d.prefix_decides_l {ω A P R r n C S b} (sym : Fp_sym_name_d hZF P R r)
    (hw : M.IsOmega ω) (fa : M.IsSetFunction I A) (product : Fp_product_d hZF ω A P R)
    (stage : Fp_stage_d hZF ω A n C S b) (hn : M.mem n ω)
    {H} (small : Generic_d M C S C H)
    {a k} (φ : Formula a k) (closed : φ.FreeClosed) (ρ : Env M k)
    (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) :
    ∃ a, H a ∧ (Forces_d M P R P φ ρ a ∨ Forces_d M P R P (.neg φ) ρ a) := by
  rcases generic_decide_l (stage.stage.order_l hZF) hZF small (forces_defined_l M P R P φ closed ρ) with yes | no
  · haveₛ⟨a,ha,forced⟩ := yes; exact ⟨a,ha,Or.inl forced⟩
  · haveₛ⟨a,ha,no⟩ := no
    refine ⟨a,ha,Or.inr ((forces_neg_l hZF.1 φ ρ a).mpr ?_)⟩
    intro p pa forced
    haveₛ⟨m,_,fp⟩ := (product.conditions p).mp pa.1
    have aa := (stage.stage.conditions a).mp (small.proper a ha).1
    have le := ((product.order p a).mp pa.2.2).2.2
    haveₛ⟨c,cut,fc⟩ := fp.restrict_l hZF (le.domain_l I fp aa)
    have hc := (stage.stage.conditions c).mpr fc
    have ca : Entry_d M c a S := (stage.stage.order c a).mpr ⟨hc,(small.proper a ha).1,fun i s is => by
      haveₛ⟨t,it,st⟩ := le i s is
      chaseₛ [cut, aa.domain]⟩
    exact no c ⟨hc,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hc),ca⟩
      ((fillₛ sym.tail_reduce_l via [pa.1]).mp forced)

/-- 判定见证只来自原前缀滤子；其真值同时覆盖全部实际尾部延伸。 -/
theoremₛ Fp_sym_name_d.prefix_global_l .. (sym hw fa product stage hn) (small) (φ : Formula 1 k) (closed : φ.FreeClosed) (ρ params) :
    ∃ a, H a ∧ (Forces_d M P R P φ ρ a ∨ Forces_d M P R P (.neg φ) ρ a) ∧
      ∀ G, Generic_d M P R P G → (∀ p, H p → G p) →
      ∀ η : Env (extension_l M hZF P R P G) k,
        (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
        (Formula.satisfies η φ ↔ Forces_d M P R P φ ρ a) := by
  haveₛ⟨a,ha,decision⟩ := sym.prefix_decides_l via []
  refine ⟨a,ha,decision,fun G generic contains η values => ?_⟩
  haveₛ truth := forcing_closed_truth_l via [product.order_l hZF]
  refine ⟨fun valid => decision.elim id (fun negative =>
      ((forcing_closed_truth_l hZF (product.order_l hZF) generic (.neg φ) closed ρ η values).mp
        ⟨a,contains a ha,negative⟩ valid).elim),
    fun forced => truth.mp ⟨a,contains a ha,forced⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 尾部齐性恢复可定义旧集合子集的前缀名字

先在地模型内构造加权名字：子名字是旧集合元素的检查名字，权重只取
给定前缀中的条件，正文由全乘积的原力迫关系分离。前缀全局判定保证
每条真实成员关系已由此前缀泛型中的条件决定。因此同一个构造名字
在每个全乘积泛型中准确解释为指定可定义子集。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 对称名字加原前缀名字作参数时，旧集合中的可定义子集已有前缀名字。
名字在选择泛型之前实际构造；不假定目标子集已在前缀扩张中。 -/
theoremₛ Fp_sym_name_d.prefix_subset_l {ω A P R W r n C S b}
    (sym : Fp_sym_name_d hZF P R r) (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d hZF ω A P R)
    (stage : Fp_stage_d hZF ω A n C S b) (hn : M.mem n ω)
    {d} (φ : UnarySchema d) (ρ : Env M d)
    (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) (D : M.Domain) :
    ∃ σ, Name_d M C σ ∧ ∀ G, Generic_d M P R P G →
      ∀ j : M.Domain → (extension_l M hZF P R P G).Domain,
        (∀ a, Gval_d M P R P G a (j a)) →
      ∀ η : Env (extension_l M hZF P R P G) d,
        (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
      ∀ Y : (extension_l M hZF P R P G).Domain,
        (∀ y, y ∈ Y → y ∈ j D) →
        (∀ a, M.mem a D → (φ.denote η (j a) ↔ j a ∈ Y)) → Qval_d M P R P G σ Y := by
  haveₛ⟨K,checks,names⟩ := check_image_l hZF stage.member D
  let δ := (ρ.push P).push R
  let ψ : BinarySchema (d+2) := {
    code := closedₛ[force_at_closed_l _ _ _ _ _ _ φ.code.closed
      (by rowₛ) rfl rfl rfl rfl] force_at_m φ.code.erase (Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ.succ))
      (.bound 3) (.bound 2) (.bound 3) .newest }
  have sat s p : ψ.denote δ s p ↔ Forces_d M P R P φ.code.erase (ρ.push s) p := by
    let f : Fin (d+1) → Term (d+4) := Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ.succ)
    have eq : (⟨fun i => (f i).eval ((δ.push s).push p),((δ.push s).push p).free⟩ : Env M (d+1)) = ρ.push s :=
      congrArg (fun g => (⟨g,((δ.push s).push p).free⟩ : Env M (d+1))) (by rowₛ)
    refine (BinarySchema.read_open _ _ δ s p).trans
      ((force_at_sat_l φ.code.erase ((δ.push s).push p) f (.bound 3) (.bound 2) (.bound 3) .newest).trans ?_)
    change Forces_d M P R P φ.code.erase _ p ↔ _; rw [eq]
  haveₛ⟨σ,ns,_,edges⟩ := name_comp_l M hZF ψ δ C K names
  refine ⟨σ,ns,fun G generic j ground η values Y sub define => ?_⟩
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  have cP : M.MemberSubset C P := fun p hp => ((stage.stage.product_read_l hZF product hn).1 p).mp hp |>.1
  have small := (stage.stage.extension_l hZF product hw hn fa generic).1
  haveₛ hb := stage_top_mem_l via []
  haveₛ⟨checked,full,_⟩ := check_map_of_gval_l via [hb.2]
  haveₛ⟨Z,value⟩ := name_value_l (R := R) (z := P) (U := G) (name_conditions_mono_l cP ns)
  have eq : Z = Y := hE.1.eq_of_same_members _ _ (fun y => ⟨fun hy => by
    haveₛ⟨s,q,sq,gq,sy⟩ := (qval_mem_l O hZF generic value).mp hy
    haveₛ⟨hs,_,forced⟩ := (edges s q).mp sq
    haveₛ⟨a,ha,check⟩ := (checks s).mp hs
    have ey : j a = y := by balance [qval_unique_l, checked]
    have trueφ := (forcing_closed_truth_l hZF O generic φ.code.erase φ.code.closed (ρ.push s) (η.push (j a))
      (Fin.cases (checked a s check) values)).mp ⟨q,gq,(sat s q).mp forced⟩
    exact ey ▸ (define a ha).mp ((UnarySchema.denote_iff φ η (j a)).mpr trueφ), fun hy => by
    obtain ⟨a,ha,rfl⟩ := (full D y).mp (sub y hy)
    haveₛ⟨s,check,ns',_⟩ := zf_check_l M hZF stage.member a
    haveₛ⟨q,hq,_,decide⟩ := sym.prefix_global_l hZF hw fa.1 product stage hn small φ.code.erase φ.code.closed
      (ρ.push s) (Fin.cases (Or.inr ns') params)
    have forced := (decide G generic (fun _ h => h.2) (η.push (j a))
      (Fin.cases (checked a s check) values)).mp ((UnarySchema.denote_iff φ η (j a)).mp ((define a ha).mpr hy))
    exact (qval_mem_l O hZF generic value).mpr ⟨s,q,
      (edges s q).mpr ⟨(checks s).mpr ⟨a,ha,check⟩,hq.1,(sat s q).mpr forced⟩,hq.2,checked a s check⟩⟩)
  balance [eq]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 由对称名字及前缀参数定义的实数回收到原前缀

实数图包含于旧自然数方块。尾部齐性恢复其实际前缀名字，正则包含的
有界绝对性再反映全部函数条件。最后直接应用于原 Ob_eval 序数解码，
不额外要求参数定义公式；内部有限参数列的共同前缀由 ProductFiniteParameters 构造。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

slotsₛ Fp_sym_name_d.prefix_subset_l [sym, hw, fa, product, stage, hn, φ, ρ, params]
slotsₛ Rp_name_d.stages_l [generic, j, ground]
/-- 从真实唯一定义恢复前缀名字，并证明其前缀解释已是实数。 -/
theoremₛ Fp_sym_name_d.prefix_real_l .. (sym hw fa product stage hn)
    {d} (φ ρ params) {G} (generic j ground) (η : Env (extension_l M hZF P R P G) d)
    (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) {x} (real : Fn0_d (j ω) (j ω) x)
    (define : ∀ y, φ.denote η y ↔ y = x) :
    ∃ σ, Name_d M C σ ∧ Qval_d M P R P G σ x ∧ Rp_value_d hZF ω A P R G x := by
  let E := extension_l M hZF P R P G
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  let D := extension_l M hZF C S C H
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  haveₛ⟨full,inj⟩ := check_map_gval_l via []
  letₛ Y := ⟪ω × ω⟫ using I with productY
  have productE := image_product_l (hEN := hE.1) (hPN := KP.exists_pair (ZF.modelsKP hE)) j inj full productY
  haveₛ⟨σ,ns,all⟩ := sym.prefix_subset_l via [od_member_s φ, Y]
  have value := all G generic j ground η values x (fun t ht => (productE t).mpr (real.1 t ht))
    (fun a _ => od_member_sat_l φ η define (j a))
  haveₛ⟨small,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have hD : D.Models ZF := by balance [preserves_zf_l, stage.stage.order_l]
  obtainₛ q from small.inhabited
  haveₛ⟨k,checkK,_,_⟩ := check_map_l (stage.stage.order_l hZF) hZF small hq
  have groundK a := (gval_check_map_l (stage.stage.order_l hZF) hZF small hq k checkK a (k a)).mpr rfl
  have commute a : e (k a) = j a := (base a (k a) (groundK a)).unique_l O hZF generic (ground a)
  haveₛ⟨y,vy⟩ := name_value_l (R := S) (z := C) (U := H) ns
  have eq : e y = x := by balance [qval_unique_l, keep]
  let δ : Env D 3 := ⟨fun i => [k ω,k ω,y].get i,fun _ => y⟩
  have formula : Fn0_d (k ω) (k ω) y ↔ Fn0_d (e (δ.bound 0)) (e (δ.bound 1)) (e (δ.bound 2)) := by transferₛ via e
  exact_pack ⟨σ,ns,value,n,C,S,b,hn,stage,k,groundK,σ,y,vy,value,
    formula.mpr (by change Fn0_d (e (k ω)) (e (k ω)) (e y); exact commute ω ▸ eq ▸ real)⟩

section
variable {M : Structure.{u}} (hE : Extensional M) (J : kpair_convention_l.Interpretation M)

private set_predicate Ob_pair_eval_d / ob_pair_eval_m (K s q y) in M using J, hE :=
  ⟪∃ A B T p, kpair_sat_l(K, A, B) ∧ Relative.Lar_tc_d(A, B, T) ∧
    kpair_sat_l(p, T, s) ∧ ob_eval_sat_l(q, p, y)⟫

end

/-- 原层参数表示中的 Ob_eval 直接给出真实恢复实例：谓词与实数族的配对、
一个已有前缀名字的参数对象和一个地序数码定义的实数，仍在该前缀。 -/
theoremₛ Fp_sym_name_d.prefix_ob_real_l {ω A P R W r n C S b τ q : M.Domain}
    (sym hw fa product stage hn) (nt : Name_d M C τ)
    {G : M.Domain → Prop} (generic j ground)
    {K A₀ Z T s p x : (extension_l M hZF P R P G).Domain}
    (value : Qval_d M P R P G r K) (parameter : Qval_d M P R P G τ s)
    (key : KPair_d (extension_l M hZF P R P G) K A₀ Z) (tc : Relative.Lar_tc_d A₀ Z T)
    (pair : KPair_d (extension_l M hZF P R P G) p T s)
    (code : Ob_eval_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l hZF) hZF generic))) (j q) p x)
    (real) :
    ∃ σ, Name_d M C σ ∧ Qval_d M P R P G σ x ∧ Rp_value_d hZF ω A P R G x := by
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  haveₛ hb := stage_top_mem_l via []
  haveₛ⟨t,check,nt',_⟩ := zf_check_l M hZF stage.member q
  haveₛ vq := stage_check_qval_l via [hb.2]
  let ρ : Env M 3 := ⟨fun i => [r,τ,t].get i,fun _ => r⟩
  let η : Env E 3 := ⟨fun i => [K,s,j q].get i,fun _ => K⟩
  exact sym.prefix_real_l hZF hw fa product stage hn ⟨closedₛ ob_pair_eval_m (.bound 1) (.bound 2) (.bound 3) .newest⟩ ρ
    (Fin.cases (Or.inl rfl) (Fin.cases (Or.inr nt) (Fin.cases (Or.inr nt') (fun i => Fin.elim0 i))))
    generic j ground η (by rowₛ) real fun y =>
    (readₛ (ob_pair_eval_sat_l hE.1 (kp_pair_l (ZF.modelsKP hE)) (η.push y)
      (.bound 1) (.bound 2) (.bound 3) .newest) : _ ↔ Ob_pair_eval_d (kp_pair_l (ZF.modelsKP hE)) K s (j q) y).trans
      ⟨fun ⟨U,B,T',p',key',tc',pair',code'⟩ => by
        obtain ⟨rfl,rfl⟩ := kpair_injective_l E key key'
        have same := Relative.lar_tc_unique_l hE.1 tc' tc
        subst T'
        exact ob_eval_unique_l (kp_pair_l (ZF.modelsKP hE)) hE (kpair_unique_l E hE.1 pair' pair ▸ code') code,
       fun eq => eq.symm ▸ ⟨A₀,Z,T,p,key,tc,pair,code⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 同一规范名字的弱齐性、顶判定与全部尾延伸真值证书

证书直接消费已构造的乘积和规范名字。冻结前缀参数使用前缀泛型中的
实际判定条件；地参数情形使用原空顶条件，两者分别保留准确的量词域。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

structure Rp_decision_d (ω A P R r : M.Domain) : Prop where
  homogeneous : ∀ n p q, M.mem p P → M.mem q P → Fp_agree_d hZF n p q →
    ∃ F s, Fp_tail_d I n P R F ∧ Entry_d M p s F ∧ Cmp_d M P R P s q
  top : ∀ o, (∀ x, ¬ M.mem x o) → ∀ {k} (φ : Formula 1 k), φ.FreeClosed → ∀ ρ : Env M k,
    (∀ i, ρ.bound i = r ∨ ∃ x, Check_d M o x (ρ.bound i)) →
      (Forces_d M P R P φ ρ o ∨ Forces_d M P R P (.neg φ) ρ o) ∧
      ∀ G, Generic_d M P R P G → ∀ η : Env (extension_l M hZF P R P G) k,
        (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
        (Forces_d M P R P φ ρ o ↔ Formula.satisfies η φ)
  prefix_decision : ∀ n C S b, M.mem n ω → Fp_stage_d hZF ω A n C S b →
    ∀ H, Generic_d M C S C H → ∀ {k} (φ : Formula 1 k), φ.FreeClosed → ∀ ρ : Env M k,
    (∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) →
      ∃ a, H a ∧ (Forces_d M P R P φ ρ a ∨ Forces_d M P R P (.neg φ) ρ a) ∧
        ∀ G, Generic_d M P R P G → (∀ p, H p → G p) →
        ∀ η : Env (extension_l M hZF P R P G) k,
          (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
          (Formula.satisfies η φ ↔ Forces_d M P R P φ ρ a)

slotsₛ Fp_sym_name_d.prefix_decides_l [sym, hw, fa, product]
theoremₛ Fp_sym_name_d.decision_l {ω A P R r} (sym hw fa product) :
    Rp_decision_d hZF ω A P R r := by
  refine ⟨fun _ _ _ => fp_tail_homogeneous_l hZF hw fa product,?_,?_⟩
  · intro o empty k φ closed ρ params
    exact ⟨by balance [sym.top_decides_l], fun _ _ _ _ => by balance [sym.top_truth_l]⟩
  · balance [sym.prefix_global_l]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原坍缩派生层的有限实数参数及地序数码

规范实数并的精确解释给出函数族，因而相对 Jensen 参数表示可直接应用。
地嵌入、相同 ω 和无新序数均由实际全乘积泛型构造；定义码随之回收
到原地模型。这里不声称参数列已经合并为规范实数并中的一个实数。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

slotsₛ Rp_name_d.stages_l [name, hw, fa, product, generic, value]
theoremₛ Rp_name_d.parameters_l {ω A P R W r} (name hw fa product) {G} (generic) {Z} (value) :
    let E := extension_l M hZF P R P G
    let hE := preserves_zf_l (product.order_l hZF) hZF generic
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M P R P G a (j a)) ∧ E.IsOmega (j ω) ∧
      ∀ U S, E.MemberSubset U Z → Relative.Lar_tc_d U Z S → ∀ x, Relative.La_d S x →
        ∃ n s p α, E.mem n (j ω) ∧ Fn0_d n Z s ∧ KPair_d E p S s ∧
          M.IsOrdinal α ∧ Ob_eval_d (kp_pair_l (ZF.modelsKP hE)) (j α) p x := by
  dsimp only
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := by balance [preserves_zf_l]
  obtainₛ b from generic.inhabited
  haveₛ⟨j,checks,full,inj,ordinals⟩ := check_map_ordinals_l via []
  have ground a := (gval_check_map_l O hZF generic hb j checks a (j a)).mpr rfl
  have omega : E.IsOmega (j ω) := by balance [image_omega_kp_l, ZF.modelsKP]
  haveₛ⟨Z₀,value₀,members⟩ := name.value_l via [fa]
  have eq := qval_unique_l value₀ value
  have functions x (hx : E.mem x Z) : Fn0_d (j ω) (j ω) x :=
    ((members x).mp (eq.symm ▸ hx)).function_l hZF hw fa product generic j ground
  letₛ u := ⟪idₛ(ω)⟫ using I
  have ne : E.mem (j u) Z := name.ground_real_l hZF hw fa product generic j ground value
    (fn0_of_function_l (ZF.modelsKP hZF) hu.1.1)
  refine ⟨j,ground,omega,fun U S sub tc x hx => ?_⟩
  haveₛ⟨n,s,p,q,hn,seq,pair,ordinal,code⟩ := Relative.dr_lar_parameters_l hE omega functions ⟨_,ne⟩ sub tc hx
  haveₛ⟨α,hα,eα⟩ := (ordinals q).mp ordinal
  exact_pack ⟨n,s,p,α,hn,seq,pair,hα,eα.symm ▸ code⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原坍缩派生 Jensen 模型不增加实数

每个实际层元素由规范实数并、内部有限参数列及地序数码定义。整列的
共同前缀由内部有限覆盖构造，尾部齐性随后恢复定义所得实数的前缀名字。
由此得到真实相对 Jensen 并类中的实数恰为原规范实数并；不假定结论，
也不要求 Woodin、外部标准自然数或外部良基性。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

slotsₛ Rp_name_d.parameters_l [name, hw, fa, product, generic, value]
theoremₛ Rp_name_d.lar_no_new_reals_l {ω A P R W r} (name hw fa product) {G} (generic) {Z} (value)
    {σ : M.Domain} (sym : Fp_sym_name_d hZF P R σ)
    {U K : (extension_l M hZF P R P G).Domain} (vk : Qval_d M P R P G σ K)
    (key : KPair_d (extension_l M hZF P R P G) K U Z)
    (sub : (extension_l M hZF P R P G).MemberSubset U Z) :
    let E := extension_l M hZF P R P G
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M P R P G a (j a)) ∧ E.IsOmega (j ω) ∧
      ∀ S, Relative.Lar_tc_d U Z S → ∀ x, Relative.La_d S x →
        (Fn0_d (j ω) (j ω) x ↔ x ∈ Z) := by
  haveₛ⟨j,ground,omega,parameters⟩ := name.parameters_l via []
  haveₛ⟨Z₀,value₀,members⟩ := name.value_l via [fa]
  have eq := qval_unique_l value₀ value
  subst Z₀
  refine ⟨j,ground,omega,fun S tc x layer => ⟨fun real => ?_,fun hx =>
    ((members x).mp hx).function_l hZF hw fa product generic j ground⟩⟩
  obtain ⟨k,s,p,q,hk,seq,pair,_,code⟩ := parameters U S sub tc x layer
  obtain ⟨n,C,T,b,τ,hn,stage,nt,vs⟩ := name.sequence_prefix_l hZF hw fa product generic j ground value hk seq
  obtain ⟨_,_,_,rp⟩ := sym.prefix_ob_real_l hZF hw fa product stage hn nt generic j ground vk vs key tc pair code real
  exact (members x).mpr rp

/-- 取谓词为实数族自身时，传递种子退化为原单集种子。 -/
theoremₛ Rp_name_d.no_new_reals_l {ω A P R W r} (name hw fa product) {G} (generic) {Z} (value) :
    let E := extension_l M hZF P R P G
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M P R P G a (j a)) ∧ E.IsOmega (j ω) ∧
      ∀ S, Tc_d Z S → ∀ x, Relative.La_d S x →
        (Fn0_d (j ω) (j ω) x ↔ x ∈ Z) := by
  obtain ⟨σ,pair⟩ := nkpair_l M hZF P r r
  have sym : Fp_sym_name_d hZF P R σ := ⟨nkpair_name_l M hZF name.name name.name pair,fun aut =>
    aut_nkpair_fixed_l hZF aut.aut name.name name.name (name.aut_fixed_l hZF product aut)
      (name.aut_fixed_l hZF product aut) pair⟩
  obtain ⟨K,vk⟩ := name_value_l (R := R) (z := P) (U := G) sym.name
  have key := nkpair_val_l (product.order_l hZF) hZF generic pair value value vk
  obtain ⟨j,ground,clock,same⟩ := name.lar_no_new_reals_l hZF hw fa product generic value sym vk key (fun _ h => h)
  exact ⟨j,ground,clock,fun S tc => same S (Relative.lar_tc_self_iff_l.mpr tc)⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原派生模型的真实完整实数空间与原种子

无新实数定理直接装配相对 Jensen 模型内部的 Baire 空间和传递种子。
所有对象来自同一个规范实数并解释，重算相对并类仍包含原模型的全部元素，
可直接供层参数表示、最小坏收益及带符号见证构造调用。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

slotsₛ Rp_name_d.parameters_l [name, hw, fa, product, generic, value]
theoremₛ Rp_name_d.derived_model_l {ω A P R W r} (name hw fa product) {G} (generic) {Z} (value) :
    let E := extension_l M hZF P R P G
    let hE := preserves_zf_l (product.order_l hZF) hZF generic
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M P R P G a (j a)) ∧ E.IsOmega (j ω) ∧
      ∀ S, ∀ tc : Tc_d Z S,
        let D := Relative.la_model_l S (ZF.models_kpi_l hE)
        let hD := Relative.la_model_zf_l S hE tc.1
        ∃ w z s : D.Domain, w.val = j ω ∧ z.val = Z ∧ s.val = S ∧
          Relative.Lr_seed_d hD w z s ∧ ∀ x : D.Domain, Relative.La_d s x := by
  dsimp only
  haveₛ⟨j,ground,omega,reals⟩ := name.no_new_reals_l via []
  refine ⟨j,ground,omega,fun S tc => ?_⟩
  have hE := preserves_zf_l (product.order_l hZF) hZF generic
  have both : Relative.Lar_tc_d Z Z S := Relative.lar_tc_self_iff_l.mpr tc
  obtain ⟨w,u,b,s,ew,eu,eb,es,seed,self⟩ := Relative.lar_self_l hE omega both (reals S tc)
  have eq : u = b := Subtype.ext (eu.trans eb.symm)
  subst u
  exact ⟨w,b,s,ew,eb,es,⟨seed.1,Relative.lar_tc_self_iff_l.mp seed.2⟩,self⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 地面参数与最小坏代码

序数码和实数参数都来自地模型。配对名字的对称性把最小性判定推到
空条件，从而在任意泛型解释中选出同一个地面序数代表的唯一最小码。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.InnerModel.Relative
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private theoremₛ dm_min_of_forced_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {H : M.Domain → Prop} (generic : Generic_d M B R z H)
    {φ : Formula 1 4} (hc : φ.FreeClosed) (ρ : Env M 3) (η : Env (extension_l M hZF B R z H) 3)
    (values : ∀ i, Qval_d M B R z H (ρ.bound i) (η.bound i))
    {u} (hu : H u) (forced : Forces_d M B R z (dm_min_m φ) ρ u) :
    Dm_min_d (preserves_zf_l O hZF generic) φ (η.bound 0) (η.bound 1) (η.bound 2) :=
  (dm_min_sat_l (preserves_zf_l O hZF generic) φ hc η).mp
    ((forcing_closed_truth_l hZF O generic (dm_min_m φ) (dm_min_closed_l hc) ρ η values).mp ⟨u,hu,forced⟩)

slotsₛ Rp_name_d.parameters_l [name, hw, fa, product, generic, value]
/-- 参数本来就在地模型时，原空顶条件迫使同一最小代码；无需先固定非空前缀。 -/
theoremₛ Fp_sym_name_d.minimum_top_l {φ : Formula 1 4} (hc : φ.FreeClosed) {ω A P R r a}
    (sym : Fp_sym_name_d hZF P R r) (hw : M.IsOmega ω) (fa : M.IsSetFunction I A)
    (product : Fp_product_d hZF ω A P R)
    {G} (generic : Generic_d M P R P G) (j : M.Domain → (extension_l M hZF P R P G).Domain) (ground : ∀ x, Gval_d M P R P G x (j x))
    {Z c} (value : Qval_d M P R P G r Z) (least : Dm_min_d (preserves_zf_l (product.order_l hZF) hZF generic) φ Z (j a) c) :
    ∃ q o τ κ, M.IsOrdinal q ∧ (∀ x, ¬ M.mem x o) ∧ Check_d M o a τ ∧ Check_d M o q κ ∧ j q = c ∧
      Forces_d M P R P (dm_min_m φ) (⟨fun i => [r,τ,κ].get i,fun _ => r⟩ : Env M 3) o ∧
      ∀ H, ∀ h : Generic_d M P R P H,
        ∀ j' : M.Domain → (extension_l M hZF P R P H).Domain,
          (∀ x, Gval_d M P R P H x (j' x)) →
        ∀ Z' : (extension_l M hZF P R P H).Domain, Qval_d M P R P H r Z' →
          Dm_min_d (preserves_zf_l (product.order_l hZF) hZF h) φ Z' (j' a) (j' q) ∧
            ∀ d, Dm_min_d (preserves_zf_l (product.order_l hZF) hZF h) φ Z' (j' a) d → d = j' q := by
  have O := product.order_l hZF
  haveₛ hE := preserves_zf_l via []
  obtainₛ p from generic.inhabited
  haveₛ⟨checks,_,_,ordinals⟩ := check_map_ordinals_of_gval_l via []
  haveₛ⟨q,oq,eq⟩ := (ordinals c).mp (least.ordinal_l hE)
  letₛ o := ⟪∅[M]⟫ with empty
  haveₛ⟨ho,go⟩ := product_empty_top_mem_l via []
  haveₛ⟨τ,ca,_,_⟩ := zf_check_l M hZF ho a
  haveₛ⟨κ,cq,_,_⟩ := zf_check_l M hZF ho q
  haveₛ va := check_map_change_l via [checks, ca]
  haveₛ vq := check_map_change_l via [checks, cq]
  let ρ : Env M 3 := ⟨fun i => [r,τ,κ].get i,fun _ => r⟩
  let η : Env (extension_l M hZF P R P G) 3 := ⟨fun i => [Z,j a,j q].get i,fun _ => Z⟩
  have forced := (sym.top_truth_l hZF hw fa product empty generic (dm_min_m φ) (dm_min_closed_l hc) ρ
    (Fin.cases (Or.inl rfl) (Fin.cases (Or.inr ⟨a,ca⟩) (Fin.cases (Or.inr ⟨q,cq⟩) (fun i => Fin.elim0 i)))) η
    (by rowₛ)).mpr
    ((dm_min_sat_l hE φ hc η).mpr (show Dm_min_d hE φ Z (j a) (j q) from eq.symm ▸ least))
  refine_pack ⟨q,o,τ,κ,oq,empty,ca,cq,eq,forced,fun H h j' ground' Z' vz => ?_⟩
  have hoH := (product_empty_top_mem_l hZF hw product empty h).2
  haveₛ⟨checked,_,_⟩ := check_map_of_gval_l via [h]
  have minimum := dm_min_of_forced_l hZF O h hc ρ envₛ[Z', j' a, j' q]
    (by rowₛ [checked a τ ca, checked q κ cq]) hoH forced
  exact ⟨minimum,fun d hd => hd.unique_l _ minimum⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 由顶条件上的统一断言判定每个原查询点 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.InnerModel.Relative
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

theoremₛ Rp_lar_pair_d.query_top_l {φ : Qs_program_l} (hc : φ.Closed)
    {ω A P R W σ a q o s t τ : M.Domain} (bundle : Rp_lar_pair_d hZF ω A P R σ)
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) A ω W)
    (product : Fp_product_d hZF ω A P R)
    (empty : ∀ x, ¬ M.mem x o) (ca : Check_d M o a s) (cq : Check_d M o q t)
    (forced : Forces_d M P R P (qs_goal_m φ) (⟨fun i => [σ,s,t].get i,fun _ => σ⟩ : Env M 3) o)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    {x : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G τ x)
    (real : Rp_value_d hZF ω A P R G x) :
    G o ∧ ((∃ p, G p ∧ Qs_force_d (qs_answer_m φ true) P R σ ω a τ o p) ∨
      ∃ p, G p ∧ Qs_force_d (qs_answer_m φ false) P R σ ω a τ o p) := by
  have O := product.order_l hZF
  have hE := preserves_zf_l O hZF generic
  have go := (fillₛ product_empty_top_mem_l via []).2
  obtain ⟨j,checks,full,inj⟩ := check_map_l O hZF generic go
  have ground z := (gval_check_map_l O hZF generic go j checks z (j z)).mpr rfl
  obtain ⟨U,name⟩ := bundle
  obtain ⟨r,_,nr,_,Z,D,K,vZ,_,vk,pair,_⟩ := name.value_l hZF product generic
  let E := extension_l M hZF P R P G
  let η : Env E 3 := ⟨[K,j a,j q].get,fun _ => K⟩
  have truth : Formula.satisfies η (qs_goal_m φ) :=
    (forcing_closed_truth_l hZF O generic _ (qs_goal_closed_l hc) envₛ[σ,s,t] η
      (by rowₛ [checks a s ca,checks q t cq])).mp ⟨o,go,forced⟩
  have hw' : E.IsOmega (j ω) := image_omega_kp_l j inj full hZF (ZF.modelsKP hE) hw
  obtain ⟨B,vB,members⟩ := nr.value_l hZF hw fa product generic
  have reals (r) (hr : E.mem r Z) : Fn0_d (j ω) (j ω) r :=
    ((members r).mp ((qval_unique_l vB vZ).symm ▸ hr)).function_l hZF hw fa product generic j ground
  have either := qs_goal_answer_l hE hc hw' pair reals truth (x := x)
  have hx : E.mem x Z := qval_unique_l vB vZ ▸ (members x).mpr real
  have side sign := (qs_truth_l hZF O generic (φ := qs_answer_m φ sign) (qs_answer_closed_l hc sign)
    (ω := ω) (a := a) go j ground vk value).mpr
  have sat sign := (qs_answer_sat_l (ZF.modelsKP hE) hc sign envₛ[K,j ω,j a,x]).mpr
  exact ⟨go,(either hx).imp (fun h => side true (sat true h)) (fun h => side false (sat false h))⟩

end YesMetaZFC.Model.Forcing.Internal
