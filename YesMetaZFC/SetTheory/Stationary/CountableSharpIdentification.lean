import YesMetaZFC.SetTheory.Stationary.CountableSharpSmall
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.SetTheory.Stationary.FullPNames
import YesMetaZFC.SetTheory.Stationary.CountableSystem
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 从上方塔和共同坍缩构造原地面 SH12 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 在可数反例模型内，实际选择两次辅助泛型。共同高度由原 SH33 选取，
    同时超过地面全部实数的大小界，故返回的地面决定集本身就是完整实数 sharp。 -/
theorem sh12_countable_l {ω η L o δ V ρ K m W P R σ A α μ S : M.Domain}
    (u : Nat → M.Domain) (onto : Function.Surjective u)
    (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo I η ω L)
    (woodin : ∀ i a, Rd_entry_d i a η → Woodin_d I a)
    (inc : ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i a η → Rd_entry_d j b η → M.mem a b)
    (empty : ∀ x, ¬ M.mem x o) (initial : Rd_entry_d o δ η) (low : V_d I δ V)
    (lim : M.IsLimitOrdinal ρ) (rK : V_d I ρ K) (bound : ∀ i a, Rd_entry_d i a η → M.mem a ρ)
    (rank : V_d I m W) (below : M.mem ρ m) (meas : Measurable_d I m) (acc : Acc M.mem W)
    (product : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (pW : M.mem P W) (rW : M.mem R W) (space : Baire_d I ω A)
    (wα : M.mem ω α) (αm : M.mem α m) (regα : M.IsRegularCardinal I α)
    (μa : M.mem μ α) (psize : M.CardinalLessOrEqual I P μ) (asize : M.CardinalLessOrEqual I A μ)
    (supp : Supp_d M P S) (sW : M.mem S W) (sσ : M.mem σ S) (ssize : M.CardinalLessOrEqual I S μ) :
    ∃ J D, Cr_task_domain_d I ω A J ∧ Cr_sharp_club_d Z ω A α D ∧
      ∀ r, M.mem r D ↔ Cr_top_d ω α P R σ r := by
  classical
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I zC
  have wm : M.mem ω m := by
    obtain ⟨_,w,_,hw',hm,_,_,_⟩ := meas
    have eq := Z.1.eq_of_same_members w ω
      (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
    exact eq ▸ hm
  have ωW := ZF.v_ordinal_mem_l I Z rank wm
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp (acc.inv ωW)
  have μm := reg.isCardinal.1.transitive α αm μ μa
  obtain ⟨B,T,carrier,order,O,_⟩ := ft_rank_exists_l Z hw reg.isLimitOrdinal rank
  obtain ⟨U,a,pow,cond,compatible,ctx⟩ := sh14_context_l zC hw fn woodin inc empty initial low lim rK
    bound reg.isLimitOrdinal rank below carrier order
  have aB := (carrier a).mpr cond.1
  obtain ⟨G,g,ga⟩ := internal_generic_l O u onto aB (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) B (h ▸ aB))
  let h := ctx G g ga
  let E := extension_l M Z B T B G
  let ZE := preserves_zf_l O Z g
  obtain ⟨e,ei,ef,eg,P₀,tr,fixed,height,np,model,trace,_,_,A₀,q,C,S,F,qu,iso⟩ :=
    fe_extension_bounded_l zC hw rank carrier order g meas
  obtain ⟨H,hH,_⟩ := g.value_set_l Z O e eg
  obtain ⟨w,iw⟩ := cr_image_total_l zC h ω
  obtain ⟨t,it⟩ := cr_image_total_l zC h m
  obtain ⟨b,ib⟩ := cr_image_total_l zC h W
  obtain ⟨C₀,S₀,j,D,f,lo,map,rel,nd,modelD⟩ := cr_rank_collapse_l zC h ZE e ei ef wm reg strong qu iso iw it ib
  obtain ⟨Q,R₀,poset⟩ := cc_order_l zC h ZE e ei ef hH product
  obtain ⟨p,hp,top⟩ := cc_top_l zC h ZE e ei ef product poset
  have pn : p ≠ Q := fun eq => KP.mem_irrefl_d (ZF.modelsKP ZE) Q (eq ▸ hp)
  let dflt : Quot (Name_eq_d M B T B G) := e o
  let v (i : Nat) : Quot (Name_eq_d M B T B G) := if en : Name_d M B (u i) then
    Quot.mk (Name_eq_d M B T B G) ⟨u i,en⟩ else dflt
  have ev : Function.Surjective v := by
    intro x
    obtain ⟨τ,τn,τv⟩ := value_name_l x
    obtain ⟨i,eq⟩ := onto τ
    refine ⟨i,?_⟩
    subst τ
    dsimp only [v]
    rw [dite_eq_left τn]
    obtain ⟨_,rfl⟩ := τv
    rfl
  obtain ⟨G',g',_⟩ := internal_generic_l poset.order v ev hp pn
  obtain ⟨_,_,jH,H,_,gH,A_H,av,l,k,γ,D_H,_,_,_,_,_,_,_,γm,μγ,maps,kg,regH,sizeH,short,_,_,
    w,J,d,Jg,dg,Cρ,root,_,decision,eq,_⟩ :=
    cr_rank_sharp_l zC h ZE e ei ef hH inc meas acc μm qu iso lo map ib rel nd modelD tr fixed height model
      trace product name pW rW poset g'
  let ZU := preserves_zf_l (product.order_l Z) Z gH
  obtain ⟨p',pg⟩ := gH.inhabited
  obtain ⟨k',ck,kf,ki⟩ := check_map_l (product.order_l Z) Z gH pg
  have same (x : M.Domain) : k' x = k x := by
    exact ((gval_check_map_l (product.order_l Z) Z gH pg k' ck x (k' x)).mpr rfl).unique_l
      (product.order_l Z) Z gH (kg x)
  obtain ⟨_,_,_,_,_,B,S',X,c,R',H',space',tc,lev,src,tasks,bp,ind,ready,hSW,F',U',en,incr,meas',large⟩ := root
  have ab := baire_unique_l I Z.1 space' space
  subst B
  obtain ⟨_,_,_,_,_,_,_,_,wγH,_,realsH,_⟩ := short
  have wγ : M.mem ω γ := (image_member_l k' ki kf).mp (by simpa only [same] using wγH)
  have regαH := small_regular_l (product.order_l Z) zC gH hw wα μa psize pg k' ki kf ck regα
  have k'g a := (gval_check_map_l (product.order_l Z) Z gH pg k' ck a (k' a)).mpr rfl
  have sizeH := cs_support_value_bound_l zC supp sσ (acc.inv sW) ssize (product.order_l Z) gH k' ki kf k'g av
  have hρ i a (h : Entry_d M i a η) : M.MemberSubset a ρ :=
    (v_ordinal_l I rK).transitive.memberSubset (bound i a h)
  have source := cr_baire_source_short_l zC rank meas space hSW tc lev src tasks bp ind ready en incr meas' large std
    αm wα regα μa asize
  have sameTop := cr_top_height_l zC (δ₀ := γ) (δ₁ := α) hw std fn product name below hρ meas gH k' ki kf k'g av sizeH
    (by
      intro δ h
      rcases h with rfl | rfl
      · exact ⟨(image_member_l k' ki kf).mpr γm,(image_member_l k' ki kf).mpr wγ,
          (by simpa only [same] using regH),(image_member_l k' ki kf).mpr μγ⟩
      · exact ⟨(image_member_l k' ki kf).mpr αm,(image_member_l k' ki kf).mpr wα,
          regαH,(image_member_l k' ki kf).mpr μa⟩)
  subst Cρ
  let U := extension_l M Z P R P (fun p => (extension_l E ZE Q R₀ Q G').mem (jH (e p)) H)
  have wU : U.IsOmega (k' ω) := image_omega_l (hEN := ZU.1) k' ki kf Z
    (internal_foundation_l (product.order_l Z) Z gH) hw
    (fun x => KP.difference_exists_d (ZF.modelsKP ZU) x (k' ω))
  -- 对称并中的旧对象恰为地面实数。短层证书给出正向的函数性，
  -- 长度零的前缀保留每个地面实数。
  have symm : ∀ y, U.mem (k' y) A_H ↔ M.mem y A := by
    intro y
    let ξ : Env M 2 := ⟨Fin.cases ω (fun _ => y),fun _ => ω⟩
    refine ⟨fun hy => (space.2 y).mpr (fn0_function_l (ZF.modelsKP Z) ?_),
      fun hy => name.ground_real_l Z hw fn product gH k' k'g av
        (fn0_of_function_l (ZF.modelsKP Z) ((space.2 y).mp hy))⟩
    have real : Fn0_d (k' ω) (k' ω) (k' y) := by simpa only [same] using realsH (k' y) hy
    exact (fn0_sat_l Z.1 ξ (.bound 0) (.bound 0) (.bound 1)).mp
      ((delta0_image_l k' ki kf (fn0_delta_l ..) ξ).mpr
        ((fn0_sat_l ZU.1 (image_env_l k' ξ) (.bound 0) (.bound 0) (.bound 1)).mpr real))
  -- 直接运输顶条件的真值，原 SH33 的实际决定集仍是 SH12 的输出。
  refine ⟨Jg,dg,tasks,source,fun r => (cr_decision_top_l Z decision).trans ⟨fun h => (sameTop r).mp h.2,?_⟩⟩
  intro top
  have top₀ := (sameTop r).mpr top
  obtain ⟨_,_,_,_,_,J',_,_,_,_,_,tasks',hr,_⟩ :=
    (cr_top_query_l Z hw fn product name gH k' k'g av).mp top₀
  exact ⟨(tasks.image_mem_of_base_l Z ZU k' ki kf hw wU symm tasks' r).mp hr,top₀⟩

end YesMetaZFC.SetTheory.Stationary
