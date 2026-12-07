import YesMetaZFC.SetTheory.Stationary.CountableSharpForce
import YesMetaZFC.SetTheory.Stationary.SupportProjection

section _merged_0_CountableSharpDenseQuotient
/-! # SH11 读取实际商的稠密度，而非整个商的基数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 实际商只需有一个小的稠密子序。添上原顶元后沿恒等稠密图回收原扩张，
    并逐个保留原任务码、序数列和顶条件查询。 -/
theorem cr_small_dense_top_l {ω η P R W o κ Q T b D σ δ r : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I D κ)
    (p : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (dense : Dense_set_d M Q T Q D)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain)
    (ig : ∀ x, Gval_d M Q T Q S x (i x))
    {σ' : (ext M Z Q T Q S).Domain}
    (name' : Rp_name_d (preserves_zf_l O Z g) (i ω) (i η) (i P) σ') :
    Cr_top_d ω δ P R σ r ↔ Cr_top_d (i ω) (i δ) (i P) (i R) σ' (i r) := by
  let E := ext M Z Q T Q S
  let ZE := preserves_zf_l O Z g
  obtain ⟨Q₀,mem⟩ := KP.exists_insert (ZF.modelsKP Z) D b
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive ω card.2)⟩
  have sz := ZF.infinite_insert_l I Z hw inf size mem
  have sub {x} (hx : M.mem x Q₀) : M.mem x Q :=
    ((mem x).mp hx).elim (fun h => (dense.1 x h).1) (fun e => e.symm ▸ (g.proper b hb).1)
  have nz {x X} (hx : M.mem x X) : x ≠ X := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) X (e ▸ hx)
  let ν : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let φ : BinarySchema 1 := {code := closedₛ entry_m (.bound 1) .newest (.bound 2)}
  obtain_dep ⟨T₀,_,graph⟩ := ZF.exists_setRelationOn_of_denote Z I φ ν Q₀
  have read x y : Entry_d M x y T₀ ↔ M.mem x Q₀ ∧ M.mem y Q₀ ∧ Entry_d M x y T :=
    (graph x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ entry_sat_l M Z.1 ..)
  have O₀ : Cond_order_d M Q₀ T₀ Q₀ :=
    ⟨fun x hx => (read x x).mpr ⟨hx,hx,O.refl x (sub hx)⟩,
      fun x y z hx hy hz xy yz => (read x z).mpr ⟨hx,hz,
        O.trans x y z (sub hx) (sub hy) (sub hz) ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩,
      fun x _ xx => (nz ((read x Q₀).mp xx).2.1 rfl).elim⟩
  obtain_dep ⟨F,_,id⟩ := aut_id_l Z Q₀ T₀ Q₀
  have b₀ := (mem b).mpr (Or.inr rfl)
  have top₀ x (hx : M.mem x Q₀) := (read x b).mpr ⟨hx,b₀,top x (sub hx)⟩
  have map : Dmap_d Q₀ T₀ Q₀ Q T Q F := by
    refine dmap_of_order_l O (fun x hx _ => ⟨x,(id x x).mpr ⟨hx,rfl⟩⟩) ?_ ?_ ?_ ?_
    · intro x y xy
      obtain_dep ⟨hx,e⟩ := (id x y).mp xy
      subst y
      exact ⟨⟨hx,nz hx⟩,sub hx,nz (sub hx)⟩
    · exact fun x y v xy xv => ((id x y).mp xy).2.trans ((id x v).mp xv).2.symm
    · intro x y u v xu yv
      obtain_dep ⟨hx,e⟩ := (id x u).mp xu
      obtain_dep ⟨hy,e'⟩ := (id y v).mp yv
      subst u v
      exact ⟨fun h => (read x y).mpr ⟨hx,hy,h⟩,fun h => ((read x y).mp h).2.2⟩
    · intro x hx hne
      obtain_dep ⟨y,yx,hy⟩ := dense.2 x hx hne
      exact ⟨y,y,(id y y).mpr ⟨(mem y).mpr (Or.inl hy),rfl⟩,yx.2.2⟩
  let G := Pull_generic_d M F S
  have gb : G b := ⟨b,(id b b).mpr ⟨b₀,rfl⟩,hb⟩
  have g₀ : Generic_d M Q₀ T₀ Q₀ G :=
    reg_generic_l O₀ O Z (map.regular_l O) g ⟨b,gb⟩
  let U := ext M Z Q₀ T₀ Q₀ G
  let ZU := preserves_zf_l O₀ Z g₀
  obtain_dep ⟨j,jc,_,_⟩ := check_map_l O₀ Z g₀ gb
  have jg x := (gval_check_map_l O₀ Z g₀ gb j jc x (j x)).mpr rfl
  obtain_dep ⟨f,fm,_,fo,fg⟩ := map.ground_l Z O₀ O g
  have fix x : f (j x) = i x := ((fg x (j x)).mp (jg x)).unique_l O Z g (ig x)
  obtain_dep ⟨s,fs⟩ := fo σ'
  let ν₁ : Env U 4 := ⟨fun n => [j ω,j η,j P,s].get n,fun _ => s⟩
  have nat : Rp_name_d ZU (j ω) (j η) (j P) s := by
    let φ := rp_name_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have he : Rp_name_d ZE (f (j ω)) (f (j η)) (f (j P)) (f s) := by rwa [fix,fix,fix,fs]
    exact (rp_name_sat_l ZU ν₁ ..).mp
      ((formula_image_l f fo fm φ ν₁).mpr ((rp_name_sat_l ZE (image_env_l f ν₁) ..).mpr he))
  have old := cr_small_top_l zC (δ := δ) (r := r) hw fa empty row card sz p name O₀ top₀ g₀ gb j jg nat
  let ν₂ : Env U 6 := ⟨fun n => [j ω,j δ,j P,j R,s,j r].get n,fun _ => s⟩
  let φ₂ := cr_top_m (.bound 0 : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have left : Formula.satisfies ν₂ φ₂ ↔ Cr_top_d (j ω) (j δ) (j P) (j R) s (j r) := cr_top_sat_l ZU ν₂ ..
  have right : Formula.satisfies (image_env_l f ν₂) φ₂ ↔
      Cr_top_d (f (j ω)) (f (j δ)) (f (j P)) (f (j R)) (f s) (f (j r)) := cr_top_sat_l ZE (image_env_l f ν₂) ..
  rw [fix,fix,fix,fix,fix,fs] at right
  exact old.trans (left.symm.trans ((formula_image_l f fo fm φ₂ ν₂).trans right))

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableSharpDenseQuotient

section _merged_1_CountableSharpAbsoluteness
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
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
include ei ef

/-- 旧有限列中的实参数都来自源。只需要在像上的实参数资格，
    因而目标也可以使用对称实数并。 -/
theorem Cr_task_domain_d.image_mem_of_base_l {ω B T : M.Domain} {B' T' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (real : ∀ y, N.mem (e y) B' ↔ M.mem y B)
    (t : Cr_task_domain_d I ω B T) (t' : Cr_task_domain_d J (e ω) B' T') (a : M.Domain) :
    N.mem (e a) T' ↔ M.mem a T := by
  have em {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := @image_member_l M N e ei ef x y
  obtain_dep ⟨C,Q,L,code,seq,labels,task⟩ := t
  obtain_dep ⟨C',Q',L',code',seq',labels',task'⟩ := t'
  have eq := scode_unique_l J ZN.1 (image_scode_l Z ZN e ei ef hw hw' code) code'
  subst C'
  have eql := ZN.1.eq_of_same_members (e L) L' fun x =>
    ((image_product_l e ei ef labels) x).trans (labels' x).symm
  subst L'
  have fs := image_fseq_l Z ZN e ei ef hw hw' seq
  constructor
  · intro h
    obtain_dep ⟨u,hu,s,hs,pair⟩ := (task' _).mp h
    obtain_dep ⟨u₀,s₀,pair₀,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 e ei ef pair
    obtain_dep ⟨n,hn,f⟩ := (seq' (e s₀)).mp hs
    have ff : N.IsSetFunctionFromTo J (e s₀) n (e B) := ⟨f.1,f.2.1,fun i hi => by
      obtain_dep ⟨y,hr,iy⟩ := f.2.2 i hi
      obtain_dep ⟨_,y₀,_,_,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 e ei ef iy
      exact ⟨e y₀,em.mpr ((real y₀).mp hr),iy⟩⟩
    have sQ := (fs _).mpr ⟨n,hn,ff⟩
    exact (task a).mpr ⟨u₀,em.mp hu,s₀,em.mp sQ,pair₀⟩
  · intro h
    obtain_dep ⟨u,hu,s,hs,pair⟩ := (task a).mp h
    obtain_dep ⟨n,hn,f⟩ := (fs (e s)).mp (em.mpr hs)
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
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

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
  obtain_dep ⟨j,jc,ifull,ii⟩ := check_map_l O Z g hb
  have eq : j = i := funext fun a => (gval_check_map_l O Z g hb j jc a (i a)).mp (ig a)
  subst j
  have hw' := image_omega_l (hEN := ZE.1) i ii ifull Z (internal_foundation_l O Z g) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (i ω))
  have fa' : E.IsSetFunctionFromTo L (i η) (i ω) (i W) := image_function_l i ii ifull fa
  have p' := p.ground_image_l Z ZE i ii ifull hw hw' fa
  obtain_dep ⟨B',b'⟩ := baire_exists_l L ZE hw'
  obtain_dep ⟨D,Q₀,U,codes,params,labels,all⟩ := tasks
  have codes' := image_scode_l Z ZE i ii ifull hw hw' codes
  have labels' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) i ii ifull labels
  obtain ⟨Q₁,seq⟩ := ZF.fseq_space_exists_l L ZE hw' B'
  obtain_dep ⟨J',new⟩ := ZF.exists_cartesianProduct ZE L (i U) Q₁
  have tasks' : Cr_task_domain_d L (i ω) B' J' := ⟨i D,Q₁,i U,codes',seq,labels',new⟩
  have task := Cr_task_domain_d.image_mem_iff_l Z ZE i ii ifull reals b'
    ⟨D,Q₀,U,codes,params,labels,all⟩ tasks'
  obtain ⟨σ',name'⟩ := rp_name_exists_l ZE hw' fa' p'
  obtain_dep ⟨C',dec'⟩ := cr_sharp_decision_l ZC' hw' (δ := i δ) (σ := σ') (J := J') p'
  obtain_dep ⟨old,trace⟩ := decision.compare_l Z ZE i ifull dec' task
    (fun r => cr_small_dense_top_l zC hw fa empty row card size p name O top dense g hb i ig name' (r := r))
  exact_pack ⟨B',J',σ',C',b',tasks',name',dec',old,trace⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpAbsoluteness
