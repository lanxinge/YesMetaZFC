import YesMetaZFC.SetTheory.Stationary.CountableSharpDenseQuotient
import YesMetaZFC.SetTheory.Stationary.SupportProjection

/-! # SH10–SH11 原顶条件真值在小强迫下的精确限制 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

section
variable {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP ZN)
include ei ef

/-- 旧有限列中的实参数都来自源。只需要在像上的实参数资格，
    因而目标也可以使用对称实数并。 -/
theorem Cr_task_domain_d.image_mem_of_base_l {ω B T : M.Domain} {B' T' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (real : ∀ y, N.mem (e y) B' ↔ M.mem y B)
    (t : Cr_task_domain_d I ω B T) (t' : Cr_task_domain_d J (e ω) B' T') (a : M.Domain) :
    N.mem (e a) T' ↔ M.mem a T := by
  have em {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := @image_member_l M N e ei ef x y
  obtain ⟨C,Q,L,code,seq,labels,task⟩ := t
  obtain ⟨C',Q',L',code',seq',labels',task'⟩ := t'
  have eq := scode_unique_l J ZN.1 (image_scode_l Z ZN e ei ef hw hw' code) code'
  subst C'
  have eql := ZN.1.eq_of_same_members (e L) L' fun x =>
    ((image_product_l e ei ef labels) x).trans (labels' x).symm
  subst L'
  have fs := image_fseq_l Z ZN e ei ef hw hw' seq
  constructor
  · intro h
    obtain ⟨u,hu,s,hs,pair⟩ := (task' _).mp h
    obtain ⟨u₀,s₀,pair₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e ei ef pair
    obtain ⟨n,hn,f⟩ := (seq' (e s₀)).mp hs
    have ff : N.IsSetFunctionFromTo J (e s₀) n (e B) := ⟨f.1,f.2.1,fun i hi => by
      obtain ⟨y,hr,iy⟩ := f.2.2 i hi
      obtain ⟨_,y₀,_,_,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 e ei ef iy
      exact ⟨e y₀,em.mpr ((real y₀).mp hr),iy⟩⟩
    have sQ := (fs _).mpr ⟨n,hn,ff⟩
    exact (task a).mpr ⟨u₀,em.mp hu,s₀,em.mp sQ,pair₀⟩
  · intro h
    obtain ⟨u,hu,s,hs,pair⟩ := (task a).mp h
    obtain ⟨n,hn,f⟩ := (fs (e s)).mp (em.mpr hs)
    have reals : N.MemberSubset (e B) B' := fun x hx => by
      obtain ⟨y,hy,rfl⟩ := (ef B x).mp hx
      exact (real y).mpr hy
    exact (task' _).mpr ⟨e u,em.mpr hu,e s,(seq' _).mpr ⟨n,hn,f.mono_target_l J reals⟩,
      image_kpair_l e ef pair⟩

/-- 原扩张与新扩张使用各自的全部实数时，旧码资格沿满成员像双向保持。 -/
theorem Cr_task_domain_d.image_mem_iff_l {ω B T : M.Domain} {B' T' : N.Domain}
    (b : Baire_d I ω B) (b' : Baire_d J (e ω) B')
    (t : Cr_task_domain_d I ω B T) (t' : Cr_task_domain_d J (e ω) B' T') (a : M.Domain) :
    N.mem (e a) T' ↔ M.mem a T := by
  apply t.image_mem_of_base_l Z ZN e ei ef b.1 b'.1 _ t' a
  intro y
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => y),fun _ => ω⟩
  exact (b'.2 (e y)).trans ⟨fun fn => (b.2 y).mpr (fn0_function_l (ZF.modelsKP Z)
    ((fn0_sat_l Z.1 ρ (.bound 0) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (fn0_delta_l ..) ρ).mpr
        ((fn0_sat_l ZN.1 (image_env_l e ρ) (.bound 0) (.bound 0) (.bound 1)).mpr
          (fn0_of_function_l (ZF.modelsKP ZN) fn))))),
    fun hr => image_function_l e ei ef ((b.2 y).mp hr)⟩

end

/-- 同时反射任务资格和顶条件真值，因而也覆盖无效的旧码。
    在右模型里，左决定集的像恰为右决定集在左任务域像上的交。 -/
theorem Cr_sharp_decision_d.compare_l {N : Structure.{v}} (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω α P R σ J D : M.Domain} {σ' J' D' : N.Domain}
    (d : Cr_sharp_decision_d ω α P R σ J D)
    (d' : Cr_sharp_decision_d (e ω) (e α) (e P) (e R) σ' J' D')
    (task : ∀ r, N.mem (e r) J' ↔ M.mem r J)
    (top : ∀ r, Cr_top_d ω α P R σ r ↔ Cr_top_d (e ω) (e α) (e P) (e R) σ' (e r)) :
    (∀ r, M.mem r D ↔ N.mem (e r) D') ∧ Sp_inter_d (e J) D' (e D) := by
  have point (r : M.Domain) : M.mem r D ↔ N.mem (e r) D' :=
    (cr_decision_top_l ZM d).trans ((and_congr (task r).symm (top r)).trans
      (cr_decision_top_l ZN d').symm)
  refine ⟨point,fun r => ⟨?_,?_⟩⟩
  · intro hr
    obtain ⟨x,hx,rfl⟩ := (ef D r).mp hr
    exact ⟨(point x).mp hx,(ef J _).mpr ⟨x,((cr_decision_top_l ZM d).mp hx).1,rfl⟩⟩
  · rintro ⟨hr,hJ⟩
    obtain ⟨x,_,rfl⟩ := (ef J r).mp hJ
    exact (ef D _).mpr ⟨x,(point x).mpr hr,rfl⟩

variable (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 向任意实际小扩张传递全部旧公式码的决定，同时构造新背景的完整实参数任务域。
    在任一先行扩张调用同一定理，即得其上实际小商的精确限制。 -/
theorem cr_small_decision_l {ω η P R W κ o Q T b D₀ B J σ δ C : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I D₀ κ)
    (p : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (reals : Baire_d I ω B) (tasks : Cr_task_domain_d I ω B J)
    (decision : Cr_sharp_decision_d ω δ P R σ J C)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (dense : Dense_set_d M Q T Q D₀)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain)
    (ig : ∀ a, Gval_d M Q T Q S a (i a)) :
    let E := ext M Z Q T Q S
    let ZE := preserves_zf_l O Z g
    let L := kp_pair_l (ZF.modelsKP ZE)
    ∃ B' J' σ' C', Baire_d L (i ω) B' ∧ Cr_task_domain_d L (i ω) B' J' ∧
      Rp_name_d ZE (i ω) (i η) (i P) σ' ∧ Cr_sharp_decision_d (i ω) (i δ) (i P) (i R) σ' J' C' ∧
      (∀ r, M.mem r C ↔ E.mem (i r) C') ∧
      ∀ r, E.mem r (i C) ↔ E.mem r C' ∧ E.mem r (i J) := by
  let E := ext M Z Q T Q S
  let ZC' := preserves_zfc_l O zC g
  let ZE := preserves_zf_l O Z g
  let L := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨j,jc,ifull,ii⟩ := check_map_l O Z g hb
  have eq : j = i := funext fun a => (gval_check_map_l O Z g hb j jc a (i a)).mp (ig a)
  subst j
  have hw' := image_omega_l (hEN := ZE.1) i ii ifull Z (internal_foundation_l O Z g) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (i ω))
  have fa' : E.IsSetFunctionFromTo L (i η) (i ω) (i W) := image_function_l i ii ifull fa
  have p' := p.ground_image_l Z ZE i ii ifull hw hw' fa
  obtain ⟨B',b'⟩ := baire_exists_l L ZE hw'
  obtain ⟨D,Q₀,U,codes,params,labels,all⟩ := tasks
  have codes' := image_scode_l Z ZE i ii ifull hw hw' codes
  have labels' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) i ii ifull labels
  obtain ⟨Q₁,seq⟩ := ZF.fseq_space_exists_l L ZE hw' B'
  obtain ⟨J',new⟩ := ZF.exists_cartesianProduct ZE L (i U) Q₁
  have tasks' : Cr_task_domain_d L (i ω) B' J' := ⟨i D,Q₁,i U,codes',seq,labels',new⟩
  have task := Cr_task_domain_d.image_mem_iff_l Z ZE i ii ifull reals b'
    ⟨D,Q₀,U,codes,params,labels,all⟩ tasks'
  obtain ⟨σ',name'⟩ := rp_name_exists_l ZE hw' fa' p'
  obtain ⟨C',dec'⟩ := cr_sharp_decision_l ZC' hw' (δ := i δ) (σ := σ') (J := J') p'
  obtain ⟨old,trace⟩ := decision.compare_l Z ZE i ifull dec' task
    (fun r => cr_small_dense_top_l zC hw fa empty row card size p name O top dense g hb i ig name' (r := r))
  exact ⟨B',J',σ',C',b',tasks',name',dec',old,trace⟩

end YesMetaZFC.SetTheory.Stationary
