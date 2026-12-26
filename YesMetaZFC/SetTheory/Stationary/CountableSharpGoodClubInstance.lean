import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubPoints
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.Model.SetTheory.Relations.RankImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep

/-! # 从原有 Woodin 与可测预算选定好壳实例 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 让传递壳覆盖低秩段，并把任意指定参数收入反坍塌像。
    低秩段及其高度都逐点固定。两种查询树使用同一个选壳论证。 -/
theoremₛ ct_parameter_hull_l {ω χ δ m V Vδ W α}
    (hw : M.IsOmega ω) (wχ : M.mem ω χ)
    (regχ : M.IsRegularCardinal I χ) (strχ : M.IsStrongLimitCardinal I χ) (rV : V_d I χ V)
    (cardδ : M.IsCardinal I δ) (rankδ : V_d I δ Vδ) (χδ : M.mem χ δ)
    (χm : M.mem χ m) (regm : M.IsRegularCardinal I m)
    (strm : M.IsStrongLimitCardinal I m) (rankm : V_d I m W) (αW : M.mem α W) :
    ∃ X c RX d RW α₀ j, M.MemberSubset V X ∧ M.mem V X ∧ Vr_d X χ V ∧
      M.mem X Vδ ∧ M.TransitiveSet X ∧ Smem_d I c X RX ∧ Smem_d I d W RW ∧
      Zc_model_d I ω c X RX ∧ Zc_model_d I ω d W RW ∧ Smap_d I ω c d X W j ∧
      M.mem ω X ∧ M.mem χ X ∧ M.mem α₀ X ∧ (∀ x, M.mem x V → Rd_entry_d x x j) ∧
      Rd_entry_d α₀ α j := by
  have wm := regm.isCardinal.1.transitive χ χm ω wχ
  have χW := ZF.v_ordinal_mem_l I Z rankm χm
  haveₛ low := ZF.v_mono_l via [Z, regm.isCardinal.1.transitive.memberSubset χm]
  haveₛ⟨f,bij⟩ := ZFC.inaccessible_enumeration_l via [rV]
  obtainₛ g, inv, _ := ⟪invₛ(f)⟫
  have inf : M.IsInfiniteCardinal I ω χ := ⟨regχ.isCardinal,
    ZF.exists_inclusionInjection Z I (regχ.isCardinal.1.transitive.memberSubset wχ)⟩
  letₛ A := ⟪((V ∪ {χ} as V₀) ∪ {V} as V₁) ∪ {α}⟫ with ins
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf ⟨g,inv.1⟩ hV₀) hV₁) ins
  haveₛ vW := ZF.v_mem_l via [Z, χm]
  have subset : M.MemberSubset A W := fun x h => ((ins x).mp h).elim
    (fun h => ((hV₁ x).mp h).elim
      (fun h => ((hV₀ x).mp h).elim (low x) (fun e => e.symm ▸ χW)) (fun e => e.symm ▸ vW))
    (fun e => e.symm ▸ αW)
  haveₛ⟨d,RW,dst,theory⟩ := zc_inaccessible_l via [wm]
  haveₛ⟨Y,dY,RY,sy,subY,yχ,elem⟩ := selem_hull_bound_l via [dst.1]
  haveₛ⟨X,F,j,c,RX,tr,iso,jbij,read,src,map⟩ := selem_collapse_l Z hw (v_transitive_l I rankm) dst sy elem
  have zj := theory.pull_l Z hw src.1 map
  have trans₀ : M.TransitiveSet V₀ := fun a ha b hb => (hV₀ b).mpr (.inl
    (((hV₀ a).mp ha).elim (fun h => v_transitive_l I rV a h b hb)
      (fun e => ZF.v_ordinal_mem_l I Z rV (e ▸ hb))))
  have trans : M.TransitiveSet V₁ := fun a ha b hb => (hV₁ b).mpr (.inl
    (((hV₁ a).mp ha).elim (fun h => trans₀ a h b hb) (fun e => (hV₀ b).mpr (.inl (e ▸ hb)))))
  have ⟨lowX,fix⟩ := mem_embedding_fixed_l Z tr jbij.1
    (fun a b x y ax by₀ => (iso.member x y a b ((read x a).mp ax) ((read y b).mp by₀)).symm)
    trans (fun x hx => (jbij.2 x (subY x ((ins x).mpr (.inl hx)))).imp fun _ h => h.2)
  have v₁ x (hx : M.mem x V) := (hV₁ x).mpr (.inl ((hV₀ x).mpr (.inl hx)))
  have χ₁ := (hV₁ χ).mpr (.inl ((hV₀ χ).mpr (.inr rfl)))
  have V₁mem := (hV₁ V).mpr (.inr rfl)
  have xv : M.MemberSubset V X := fun x h => lowX x (v₁ x h)
  have χx := lowX χ χ₁
  have Vx := lowX V V₁mem
  have wx := xv ω (ZF.v_ordinal_mem_l I Z rV wχ)
  haveₛ⟨C,F,CW,FW,history,_⟩ := vr_source_l Z rankm regm.isLimitOrdinal χm rV
  have relW : Vr_d W χ V := ⟨C,F,CW,FW,fun t _ => history t⟩
  have rr := (rr_rank_mem_l I (ZF.modelsKP Z) dst (v_transitive_l I rankm) χW vW).mpr relW
  have move := ((rr_rank_truth_l I).mp rr).pull_l I Z hw src.1 dst.1 map
    (v := Fin.cases V (fun _ : Fin 1 => χ)) (by closedₛ) (by rowₛ)
  have relX := (rr_rank_mem_l I (ZF.modelsKP Z) src tr χx Vx).mp ((rr_rank_truth_l I).mpr move)
  have αY := subY α ((ins α).mpr (.inr rfl))
  haveₛ⟨α₀,αx,entry⟩ := jbij.2 α αY
  haveₛ⟨f,fi⟩ := yχ
  have xχ := ZF.exists_compositionInjection Z I jbij.1 fi
  -- 传递壳的实际秩像给出统一界，直接进入单塔的秩层。
  have xV := ZF.rk_transitive_mem_l I Z tr cardδ χδ xχ rankδ
  exact ⟨X,c,RX,d,RW,α₀,j,xv,Vx,relX,xV,tr,src,dst,zj,theory,map,wx,χx,αx,
    fun x h => fix x (v₁ x h),entry⟩

/-- 从塔高、上方有界 Woodin 序列和同一上方可测基数构造好壳函数。
    ρ 是原序列值域的并，由可测基数的正则性严格界在其下方。
    χ 由塔的 Woodin 性选出。原壳、有限序列空间、闭包函数和俱乐部均在塔高以下。 -/
theoremₛ cr_good_club_exists_l {ω η o κ δ ν m}
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (empty : ∀ x, ¬ M.mem x o) (row : Rd_entry_d o κ η)
    (under : ∀ i a, Rd_entry_d i a η → M.mem a m)
    (meas : Measurable_d I m) (acc : Acc M.mem m)
    (δκ : M.mem δ κ) (wd : Woodin_d I δ) (νδ : M.mem ν δ) :
    ∃ χ V X c RX α₀ α Vδ A D T f C, M.mem ν χ ∧ M.mem χ δ ∧ M.mem α m ∧
      M.mem κ α ∧ M.IsRegularCardinal I α ∧ V_d I δ Vδ ∧
      M.mem ω χ ∧ M.IsRegularCardinal I χ ∧ M.IsStrongLimitCardinal I χ ∧ V_d I χ V ∧ M.MemberSubset V X ∧ M.mem V X ∧ Vr_d X χ V ∧
      M.mem X Vδ ∧ M.TransitiveSet X ∧ Smem_d I c X RX ∧ Zc_model_d I ω c X RX ∧
      M.mem ω X ∧ M.mem χ X ∧ M.mem α₀ X ∧
      Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧ Cr_long_d CM ω A (fun r => M.mem r D) ∧
      (∃ B S σ J, Fp_product_d Z ω η B S ∧ Rp_name_d Z ω η B σ ∧
        Cr_task_domain_d I ω A J ∧ Cr_sharp_decision_d ω α B S σ J D ∧
        M.mem A Vδ ∧ M.mem J Vδ ∧ M.mem D Vδ ∧
        ∀ r, M.mem r D ↔ Cr_top_d ω α B S σ r) ∧
      Fseq_space_d I ω X T ∧ M.IsSetFunctionFromTo I f T X ∧ Cc_club_d I ω X C ∧
      M.mem T Vδ ∧ M.mem f Vδ ∧ M.mem C Vδ ∧
      (∀ Y, Fs_closed_d I ω f Y → ¬ Cr_bad_shell_d I ω χ α₀ X D Y) ∧
      ∀ Y, M.mem Y C → Bh_elem_d I ω X Y ∧ M.mem ω Y ∧ M.mem χ Y ∧ M.mem α₀ Y ∧
        Fs_closed_d I ω f Y ∧ ¬ Cr_bad_shell_d I ω χ α₀ X D Y := by
  obtainₛ L, range := ⟪ranₛ(η)⟫ via seq.function, seq.domain
  have fn : M.IsSetFunctionFromTo I η ω L := ⟨seq.function,seq.domain,fun i hi => by
    haveₛ⟨h,edge⟩ := (seq.domain i).mp hi
    exact ⟨h,(range h).mpr ⟨i,edge⟩,edge⟩⟩
  have κm := under o κ row
  haveₛ⟨w,K,hw₀,wκ,regκ,strκ,rK,_⟩ := seq.woodin o κ row
  have w₀ : w = ω := hw₀.eq_l Z.1 hw
  subst w
  let kp := ZF.modelsKP Z
  have wm := meas.1.1.transitive κ κm ω wκ
  have regm := meas.regular_l I Z
  have strm := meas.strong_limit_l I CM
  -- 内部 ω 上的实际函数值域由 m 的正则性界住。
  have lowL : M.MemberSubset L m := fun a ha => by
    balance via [(range a).mp ha]
  haveₛ⟨β,βm,ub⟩ := (regm.range_bounded_of_domain_mem Z I wm (fn.mono_target_l I lowL) range).exists_bound
  obtainₛ ρ, un := ⟪⋃L⟫
  have oρ : M.IsOrdinal ρ := Structure.IsOrdinal.of_union kp un (fun a ha => meas.1.1.mem (lowL a ha))
  have below : M.mem ρ m := ordinal_down_l kp oρ meas.1.1 (b := β) (fun x hx => by
    haveₛ⟨a,ha,xa⟩ := (un x).mp hx
    exact (ub a ha).elim (fun eq => eq ▸ xa) (fun h => (meas.1.1.mem βm).transitive a h x xa)) βm
  have bound i a (ia : Rd_entry_d i a η) : M.mem a ρ := by
    haveₛ⟨j,s,jw⟩ := hw.1.2 i (by chaseₛ)
    chaseₛ [fn] at j as ⟨b,ab,jb⟩
    exact (un a).mpr ⟨b,ab,seq.increasing i j a b s.predecessor_mem ia jb⟩
  have κρ := bound o κ row
  have lim : M.IsLimitOrdinal ρ := ⟨oρ,⟨κ,κρ⟩,fun x hx => by
    haveₛ⟨a,ha,xa⟩ := (un x).mp hx
    haveₛ⟨i,ia⟩ := (range a).mp ha
    balance via []⟩
  have wρ := oρ.transitive κ κρ ω wκ
  haveₛ⟨W,rankm⟩ := ZF.v_exists_l I Z meas.1.1
  have ρW := ZF.v_ordinal_mem_l I Z rankm below
  have lW := v_subset_mem_l I rankm ρW (fun a ha => by
    haveₛ⟨i,edge⟩ := (range a).mp ha
    balance [bound i])
  have ηW := v_relation_mem_l I rankm regm.isLimitOrdinal ρW (fun p hp => by
    haveₛ⟨a,b,hp'⟩ := fn.1.1 p hp
    have ab : Rd_entry_d a b η := ⟨p,hp',hp⟩
    exact ⟨a,lim.1.transitive ω wρ a (by chaseₛ),b,bound a b ab,hp'⟩)
  haveₛ⟨α,U,ρα,αm,wa,regα,strα,rU,ηU,lU⟩ := sh12_comparison_height_l CM hw meas rankm ηW lW below
  have κa := regα.isCardinal.1.transitive ρ ρα κ κρ
  haveₛ⟨cU,RU,mU,theoryU⟩ := zc_inaccessible_l via [wa]
  let N := smdl_structure_l I (R := RU) mU.1.2.1
  let ZN := ZFC.models_zf_l (theoryU.native_l I Z hw)
  have full := smem_full_l I mU (v_transitive_l I rU)
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  let w : N.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z rU wa⟩
  let a : N.Domain := ⟨η,ηU⟩
  let l : N.Domain := ⟨L,lU⟩
  have wN : N.IsOmega w := by
    let nU : Nonempty {x // M.mem x U} := ⟨w⟩
    let ξ : Env (rt_model_l U nU) 1 := ⟨fun _ => w,fun _ => w⟩
    let φ : Formula 1 1 := Formula.isOmega .newest
    exact (Formula.satisfies_isOmega_iff (⟨ξ.bound,ξ.free⟩ : Env N 1) .newest).mp
      ((smem_formula_l I mU nU φ ξ).mp
        ((Formula.satisfies_isOmega_iff ξ .newest).mpr (rt_omega_l (v_transitive_l I rU) nU Z.1 w hw)))
  have fN : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) a w l := by
    let ξ' := @image_env_l N M Subtype.val 3 envₛ[w, l, a]
    have sat : Formula.satisfies ξ' (fn0_m (.bound 0) (.bound 1) (.bound 2)) := by
      balance [Iff.mpr, fn0_sat_l, Z.1, fn0_of_function_l]
    apply fn0_function_l (ZF.modelsKP ZN)
    transferₛ from sat via mU using [(v_transitive_l I rU)]
  haveₛ⟨B,S,product⟩ := fp_product_l ZN wN fN
  have prod := Fp_product_d.ground_image_l ZN Z Subtype.val ni full wN hw fN product
  have wdδ := wd
  haveₛ⟨_,Vδ,_,_,regδ,_,rankδ,_⟩ := wdδ
  haveₛ⟨P,carrier⟩ := ct_carrier_exists_l I Z ω Vδ
  haveₛ⟨R,order,_,rel⟩ := ct_order_exists_l Z carrier
  have pK := v_subset_mem_l I rK (ZF.v_mem_l I Z rankδ rK δκ)
    (fun a ha => ((carrier a).mp ha).1.1)
  have sK := v_relation_mem_l I rK regκ.isLimitOrdinal pK (fun p hp => by
    haveₛ⟨a,b,pair⟩ := rel p hp
    haveₛ⟨pa,pb,_⟩ := (order a b).mp ⟨p,pair,hp⟩
    balance via [])
  haveₛ⟨χ,νχ,χδ,wχ,regχ,strχ⟩ := woodin_inaccessible_above_l I CM hw wd νδ
  haveₛ⟨V,rV⟩ := ZF.v_exists_l I Z regχ.isCardinal.1
  have χm := meas.1.1.transitive δ (meas.1.1.transitive κ κm δ δκ) χ χδ
  obtain ⟨X,c,RX,d,RW,α₀,j,xv,Vx,relX,xV,tr,src,dst,zj,theory,map,wx,χx,αx,fix,entry⟩ :=
    ct_parameter_hull_l CM hw wχ regχ strχ rV regδ.isCardinal rankδ χδ χm regm strm rankm
      (ZF.v_ordinal_mem_l I Z rankm αm)
  have b : Cr_good_budget_d Z ω η B.val S.val L o κ P R δ Vδ χ V X c RX α₀ ρ m W d RW α U K j :=
    ⟨hw,seq,fn,empty,row,lim,bound,below,meas,rankm,κa,αm,wa,regα,strα,rU,B.property,S.property,prod,rK,
      pK,sK,δκ,wd,rankδ,xV,carrier,order,χδ,wχ,regχ,strχ,rV,xv,tr,src,dst,zj,theory,map,wx,χx,αx,
      fix,entry⟩
  haveₛ⟨A,D,T,f,C,ba,sharp,space,ff,club,avoid,good⟩ := (b.club_l CM acc).points_l CM hw src ⟨wx,χx,αx⟩
  -- 函数图界在 T×X 中，俱乐部界在 X 的幂集中。
  have wV := v_transitive_l I rankδ X xV ω wx
  have tV := ZF.v_fseq_mem_l I Z rankδ regδ.isLimitOrdinal hw wV xV space
  obtainₛ P₀, rect := ⟪T × X⟫ using I
  have fV := v_subset_mem_l I rankδ (ZF.v_product_mem_l I Z rankδ regδ.isLimitOrdinal tV xV rect)
    (fun p hp => by
      haveₛ⟨a,b,pair⟩ := ff.1.1 p hp
      have edge : Rd_entry_d a b f := ⟨p,pair,hp⟩
      exact (rect p).mpr ⟨a,by chaseₛ,b,by chaseₛ,pair⟩)
  obtainₛ P₁, pow := ⟪𝒫(X)⟫
  have cV := v_subset_mem_l I rankδ (fillₛ v_power_mem_l via [regδ.isLimitOrdinal])
    (fun Y h => (pow Y).mpr (club.members Y h).1)
  -- 同一个地面 sharp 既检验坏壳，也等于原全乘积的实际顶条件判定集。
  obtain ⟨σ,name⟩ := rp_name_exists_l Z hw fn prod
  have inc i j a b (s : M.SuccessorOf j i) (ia : Rd_entry_d i a η) (jb : Rd_entry_d j b η) :=
    seq.increasing i j a b s.predecessor_mem ia jb
  haveₛ⟨μ,S₀,budget⟩ := sh12_rank_budget_l CM hw fn seq.woodin inc lim bound below meas rankm αm wa regα strα
    rU B.property S.property prod name ba
  have accW := image_rank_acc_l Z id (fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩) acc rankm
  haveₛ⟨J,D₀,tasks,sharp₀,dec,long,law⟩ := budget.sharp_l CM accW
  have eq := Cr_sharp_club_d.eq_l Z regα sharp₀ sharp
  subst D₀
  -- 全部公式码和有限实参数列也在该极限秩层中。
  have aV := ZF.v_function_space_mem_l I Z rankδ regδ.isLimitOrdinal wV (fun _ h => h) ba.2
  have jV : M.mem J Vδ := by
    haveₛ⟨C₀,Q₀,L₀,code,params,labels,all⟩ := tasks
    have c₀V := scode_rank_mem_l Z hw regδ.isLimitOrdinal rankδ wV code
    have q₀V := ZF.v_fseq_mem_l I Z rankδ regδ.isLimitOrdinal hw wV aV params
    have l₀V := ZF.v_product_mem_l I Z rankδ regδ.isLimitOrdinal c₀V wV labels
    balance [ZF.v_product_mem_l, Z, regδ.isLimitOrdinal]
  have dV := v_subset_mem_l I rankδ jV (fun r hr => ((cr_decision_top_l Z dec).mp hr).1)
  exact_pack ⟨χ,V,X,c,RX,α₀,α,Vδ,A,D,T,f,C,νχ,χδ,αm,κa,regα,rankδ,wχ,regχ,strχ,rV,xv,Vx,relX,xV,tr,src,zj,
    wx,χx,αx,ba,sharp,long,⟨B.val,S.val,σ,J,prod,name,tasks,dec,aV,jV,dV,law⟩,space,ff,club,tV,fV,cV,avoid,good⟩

end YesMetaZFC.SetTheory.Stationary
