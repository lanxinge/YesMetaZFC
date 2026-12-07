import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightStage
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalAlignment
import YesMetaZFC.SetTheory.Pmax.Condition.CircleCode
import YesMetaZFC.SetTheory.InnerModel.Relative.CountableLevel
import YesMetaZFC.SetTheory.InnerModel.Relative.RealCapture
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedCollapse

section _merged_0_CriticalHeightBound
/-! # 早期行的实际高度界与临界点固定 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section Prefix
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同时切下原行表、原箭头表和真实滤子表。所有保留后继及极限的检验仍由原见证给出。 -/
theorem co_history_height_prefix_l {ω z c κ J α T Q G H β : M.Domain}
    (h : Co_trans_history_d Z ω z c κ J α T Q G H)
    (oβ : M.IsOrdinal β) (sub : M.MemberSubset β α) (zβ : M.mem z β) :
    ∃ T' Q' G' H', Co_trans_history_d Z ω z c κ J β T' Q' G' H' ∧
      ∀ i a, Rd_entry_d i a Q' ↔ M.mem i β ∧ Rd_entry_d i a Q := by
  obtain_dep ⟨T',ord,inc,read⟩ := il_order_prefix_l Z h.diagram.order oβ sub
  obtain_dep ⟨Q',G',diag,_,_,rows,arrows⟩ := il_diagram_prefix_l Z h.diagram sub ord inc read
  obtain_dep ⟨H',hf,hread⟩ := ZF.exists_restriction Z I H β
  have step : Il_input_successors_d Z ω β Q' G' z κ J H' := by
    refine ⟨⟨hf,fun i u v iu iv => h.steps.1.2 i u v ((hread i u).mp iu).2 ((hread i v).mp iv).2⟩,?_⟩
    intro i k iβ s
    obtain_dep ⟨u,iu,check⟩ := h.steps.2 i k (sub i iβ) s
    refine ⟨u,(hread i u).mpr ⟨iβ,iu⟩,?_⟩
    intro p a b d X R e Y S j zp ka jb kd src ie dst kj
    exact check p a b d X R e Y S j ((arrows z k p).mp zp).2 ka jb ((rows k d).mp kd).2 src
      ((rows i e).mp ie).2 dst ((arrows k i j).mp kj).2
  have limits : Il_input_limits_d Z β Q' G' := by
    intro i a X R iβ lim ia dst y yX
    obtain_dep ⟨k,ki,f,x,kf,xy⟩ := h.limits i a X R (sub i iβ) lim ((rows i a).mp ia).2 dst y yX
    exact_pack ⟨k,ki,f,x,(arrows k i f).mpr ⟨iβ,kf⟩,xy⟩
  refine_pack ⟨T',Q',G',H',⟨diag,fun i j jβ ij => (read i j).mpr ⟨h.linear i j (sub j jβ) ij,jβ⟩,
    (rows z c).mpr ⟨zβ,h.first⟩,?_,step,limits,?_⟩,rows⟩
  · intro i iβ
    obtain_dep ⟨a,X,R,ia,tr,src⟩ := h.rows i (sub i iβ)
    exact_pack ⟨a,X,R,(rows i a).mpr ⟨iβ,ia⟩,tr,src⟩
  · intro i u iu
    exact ⟨((hread i u).mp iu).1,(h.filter_index i u ((hread i u).mp iu).2).2⟩

end Prefix

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对全长原史任一指定行，先使用同一条真实初段，再应用固定长度的共同解析秩。 -/
theorem cl_history_small_height_l {ω Ω z c X R κ J P α T Q G H i β D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (βD : M.mem β D)
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (end' : M.SuccessorOf β i)
    (bound : ∀ j, M.mem j β → j = Ω ∨ M.mem j Ω) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ D ∧
      ∀ a Y S, Rd_entry_d i a Q → Smem_d I a Y S → M.TransitiveSet Y →
        ∀ θ, M.IsOrdinal θ → M.MemberSubset θ Y → M.mem θ δ := by
  have oi := hist.diagram.order.ordinal.mem iα
  have oβ := KP.successor_isOrdinal K oi end'
  have sub : M.MemberSubset β α := fun j hj => ((end' j).mp hj).elim
    (hist.diagram.order.ordinal.transitive i iα j) (fun eq => (Z.1.eq_of_same_members j i eq).symm ▸ iα)
  have zβ := oβ.empty_mem_of_nonempty K ⟨i,end'.predecessor_mem⟩ zero
  obtain_dep ⟨T',Q',G',H',pre,read⟩ := co_history_height_prefix_l Z hist oβ sub zβ
  obtain_dep ⟨δ,oδ,δD,limit⟩ := il_height_stage_l CM wf hw zero root iter tr src native small cD βD end' bound
  exact ⟨δ,oδ,δD,fun a Y S ia model trY =>
    limit T' Q' G' H' a Y S pre ((read i a).mpr ⟨end'.predecessor_mem,ia⟩) model trY⟩

/-- 指定较高地模型同时界定早期行的全部序数初段。 -/
theorem cl_history_height_model_below_l {ω Ω z c X R κ J P α T Q G H γ i D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (lim : M.IsLimitOrdinal γ) (iγ : M.mem i γ)
    (γΩ : ∀ j, M.mem j γ → j = Ω ∨ M.mem j Ω) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ γ ∧
      ∀ a Y S, Rd_entry_d i a Q → Smem_d I a Y S → M.TransitiveSet Y →
        ∀ β, M.IsOrdinal β → M.MemberSubset β Y → M.mem β δ := by
  have oi := lim.1.mem iγ
  obtain_dep ⟨β,oβ,s⟩ := KP.ordinal_successor_l K oi
  obtain_dep ⟨j,jγ,ij⟩ := lim.2.2 i iγ
  have bj : M.MemberSubset β j := fun x hx => ((s x).mp hx).elim
    ((lim.1.mem jγ).transitive i ij x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ij)
  have bγ : M.mem β γ := (ordinal_subset_cases_l K oβ (lim.1.mem jγ) bj).elim
    (fun eq => eq.symm ▸ jγ) (lim.1.transitive j jγ β)
  obtain_dep ⟨δ,oδ,δD,lt⟩ := cl_history_small_height_l CM wf hw zero root iter tr src native small cD
    ((height β oβ).mpr bγ) hist iα s (fun j jb => γΩ j (lim.1.transitive β bγ j jb))
  exact ⟨δ,oδ,(height δ oδ).mp δD,lt⟩

/-- 可数传递 ZFC 地模型的序数高度为 γ 时，同一原史直到 γ 行的临界像恰为 γ。 -/
theorem cl_history_height_model_fixed_l {ω Ω z c X R κ J P α T Q G H γ D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (γα : M.mem γ α) (lim : M.IsLimitOrdinal γ) (γΩ : M.MemberSubset γ Ω) :
    ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f := by
  apply cl_history_height_fixed_l Z hw zero root hist γα lim
  intro i a Y S iγ ia dst b bY ob
  obtain_dep ⟨δ,_,δγ,lt⟩ := cl_history_height_model_below_l CM wf hw zero root iter tr src native small cD height hist
    (hist.diagram.order.ordinal.transitive γ γα i iγ) lim iγ (fun j hj => .inr (γΩ j hj))
  obtain_dep ⟨Y',S',trY,model⟩ := hist.model_l Z ia
  have yy := (smdl_unique_l I model.1 dst.1).1
  exact lim.1.transitive δ δγ b (lt a Y S ia dst (yy ▸ trY) b ob ((yy ▸ trY).memberSubset bY))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalHeightBound

section _merged_1_CriticalRelativeLevel
/-! # 相对 Jensen 层读取根实码并控制实际原史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 对实际可数传递原根选出一个二值实码，以其单点集的传递闭包作为相对构造种子。 -/
theorem cl_root_real_seed_l {ω c X R : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (model : Smdl_d I c X R) (size : M.CardinalLessOrEqual I X ω) :
    ∃ x B S, Rc_read_d I ω x c ∧ (∀ y, M.mem y B ↔ y = x) ∧ Tc_d B S ∧ M.CardinalLessOrEqual I S ω := by
  obtain_dep ⟨f,id⟩ := ZF.exists_identityBijection Z I ω
  have inf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,⟨f,id.1⟩⟩
  obtain_dep ⟨A,tA,cA,xA,pA⟩ := ZF.h_pair_container_l Z hw inf tr size
  have rA : M.MemberSubset R A := by
    intro p pr
    obtain_dep ⟨a,b,pair⟩ := model.2.2.1 p pr
    have ab := model.2.2.2 a b ⟨p,pair,pr⟩
    exact pA p a b ab.1 ab.2 pair
  obtain_dep ⟨D,add⟩ := KP.exists_insert K A X
  obtain_dep ⟨E,add'⟩ := KP.exists_insert K D R
  have tD : M.TransitiveSet D := fun a ad b ab => (add b).mpr (.inl
    (((add a).mp ad).elim (fun h => tA a h b ab) (fun e => xA b (e ▸ ab))))
  have tE : M.TransitiveSet E := fun a ae b ab => (add' b).mpr (.inl
    (((add' a).mp ae).elim (fun h => tD a h b ab) (fun e => (add b).mpr (.inl (rA b (e ▸ ab))))))
  have cnt := ZF.countable_insert_l I Z hw (ZF.countable_insert_l I Z hw cA add) add'
  obtain_dep ⟨T,tT,cT,_,pT⟩ := ZF.h_pair_container_l Z hw inf tE cnt
  have cT' := pT c X R ((add' X).mpr (.inl ((add X).mpr (.inr rfl)))) ((add' R).mpr (.inr rfl)) model.1
  obtain_dep ⟨x,code⟩ := rc_read_exists_l Z hw tT cT' cT
  obtain_dep ⟨B,single⟩ := KP.exists_singleton K x
  obtain_dep ⟨o,empty⟩ := KP.exists_empty K
  have bω := ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun y hy => (empty y hy).elim))
    (fun y => (single y).trans (or_iff_right (empty y)).symm)
  obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I Z B
  have sω := tc_reals_bound_l CM hw inf (fun y hy => (single y).mp hy ▸ rc_read_binary_l Z code) bω tc
  exact_pack ⟨x,B,S,code,single,tc,sω⟩

/-- 实码随种子进入相对层以后，原成员模型的根码通过同一良基数字关系在层内恢复。
    层的可数性来自种子和层号；原生 ZFC 从真实成员结构运输到仓库使用的关系呈示。 -/
theorem cl_relative_source_l {ω x c S α D : M.Domain} (hw : M.IsOmega ω)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oa : M.IsOrdinal α) (smallα : M.CardinalLessOrEqual I α ω)
    (lev : Ja_value_d S α D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC) :
    M.TransitiveSet D ∧ M.CardinalLessOrEqual I D ω ∧ M.mem c D ∧
      ∃ d R, ∃ src : Smem_d I d D R, (smdl_structure_l I (R := R) src.1.2.1).Models ZFC := by
  have H := ZF.models_kpi_l Z
  have tr := ja_transitive_l S H trS lev
  have xD := ja_seed_l S H lev x xS
  obtain_dep ⟨d,R,p,m⟩ := smdl_membership_l I Z ⟨x,xD⟩
  let src : Smem_d I d D R := ⟨p,m⟩
  let N := smdl_structure_l I (R := R) src.1.2.1
  let f : (rt_model_l D dn).Domain → N.Domain := fun a => a
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have nZ := co_native_models_image_l f (fun a => ⟨a,rfl⟩)
    (fun a b => (smem_member_l I src.1 src.2 (f a) (f b)).symm) ext native
  let W := ZFC.models_zf_l nZ
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := smem_full_l I src tr
  obtain_dep ⟨w,ow⟩ := ZF.exists_omega W
  have ww : M.IsOmega (e w) := image_omega_l (hEN := Z.1) e ei ef W
    (fun _ => KP.mem_minimal_exists_d K) ow (fun t => KP.difference_exists_d K t (e w))
  have ew := Z.1.eq_of_same_members (e w) ω (fun t => ⟨ww.2 ω hw.1 t,hw.2 _ ww.1 t⟩)
  let b : N.Domain := ⟨x,xD⟩
  have rc : Rc_read_d I (e w) (e b) c := ew.symm ▸ code
  obtain_dep ⟨y,_,ey⟩ := rc_read_pull_l W Z e ei ef (b := b) ow rc
  exact_pack ⟨tr,ja_countable_l CM hw trS oa smallS smallα lev,ey ▸ y.property,d,R,src,nZ⟩

/-- 用相对层的实码恢复原根，再对同一历史应用实际小坍缩及解析秩。 -/
theorem cl_relative_critical_l {ω Ω z c X R κ J P α T Q G H γ x S η D : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oη : M.IsOrdinal η) (smallη : M.CardinalLessOrEqual I η ω)
    (lev : Ja_value_d S η D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC)
    (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (γα : M.mem γ α) (lim : M.IsLimitOrdinal γ) (γΩ : M.MemberSubset γ Ω) :
    ∃ f, It_map_d G z γ f ∧ Rd_entry_d κ γ f := by
  obtain_dep ⟨tr,small,cD,d,R',src,nZ⟩ := cl_relative_source_l CM hw code xS trS smallS oη smallη lev native
  exact cl_history_height_model_fixed_l CM wf hw zero root iter tr src nZ small cD height hist γα lim γΩ

/-- 用较高的相对层界定指定行的整个真实序数截口。 -/
theorem cl_relative_stage_below_l {ω Ω z c X R κ J P α T Q G H i γ x S η D a Y R₁ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iter : Co_iterable_d Z ω Ω z c κ J)
    (code : Rc_read_d I ω x c) (xS : M.mem x S) (trS : M.TransitiveSet S)
    (smallS : M.CardinalLessOrEqual I S ω) (oη : M.IsOrdinal η) (smallη : M.CardinalLessOrEqual I η ω)
    (lev : Ja_value_d S η D) {dn : Nonempty {y // M.mem y D}} (native : (rt_model_l D dn).Models ZFC)
    (height : ∀ δ, M.IsOrdinal δ → (M.mem δ D ↔ M.mem δ γ))
    (hist : Co_trans_history_d Z ω z c κ J α T Q G H)
    (iα : M.mem i α) (lim : M.IsLimitOrdinal γ) (iγ : M.mem i γ) (γΩ : M.MemberSubset γ Ω)
    (ia : Rd_entry_d i a Q) (dst : Smem_d I a Y R₁) (trY : M.TransitiveSet Y) :
    ∃ β, M.IsOrdinal β ∧ M.mem β γ ∧ ∀ y, M.mem y β ↔ M.mem y Y ∧ M.IsOrdinal y := by
  obtain_dep ⟨tr,small,cD,d,R',src,nZ⟩ := cl_relative_source_l CM hw code xS trS smallS oη smallη lev native
  obtain_dep ⟨δ,_,δγ,lt⟩ := cl_history_height_model_below_l CM wf hw zero root iter tr src nZ small cD height hist iα lim iγ
    (fun j hj => .inr (γΩ j hj))
  let φ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest,delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => Y⟩
  obtain ⟨β,r⟩ := KP.separation_exists_d K φ ρ Y
  have cut y : M.mem y β ↔ M.mem y Y ∧ M.IsOrdinal y := (r y).trans
    (and_congr_right fun _ => readₛ KP.ord0_sat_l K _ .newest)
  have oβ : M.IsOrdinal β := KP.ordinal_of_transitive_l K
    (fun x hx y hy => (cut y).mpr ⟨trY x ((cut x).mp hx).1 y hy,((cut x).mp hx).2.mem hy⟩)
    (fun y hy => ((cut y).mp hy).2)
  exact ⟨β,oβ,lim.1.transitive δ δγ β (lt a Y R₁ ia dst trY β oβ (fun y hy => ((cut y).mp hy).1)),cut⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CriticalRelativeLevel
