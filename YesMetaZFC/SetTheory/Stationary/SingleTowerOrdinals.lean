import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # 单塔的传递像含有原扩张中的全部序数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G

include hw woodin rank carrier in
/-- 在扩张内的真实常值图上作序数最小反例，得到坍塌像的序数共尾性。 -/
theorem ct_ordinal_dominates_l
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
    {α : M.Domain} (oα : M.IsOrdinal α) {r : (N).Domain} (ir : Ft_image_d Z order generic α r) :
    (N).IsOrdinal r ∧ (E).IsOrdinal (π r) ∧ (E).MemberSubset (e α) (π r) := by
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
  let k := ZF.modelsKP ZE
  let s := ZF.modelsKP ZN
  have abs (p : (N).Domain) : (N).IsOrdinal p ↔ (E).IsOrdinal (π p) := by
    let ρ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
    exact (KP.ord0_sat_l s ρ .newest).symm.trans
      ((delta0_image_l π pi pf (KP.ord0_delta_l _) ρ).trans (KP.ord0_sat_l k _ .newest))
  have old (a : M.Domain) (oa : M.IsOrdinal a) (p : (N).Domain)
      (ip : Ft_image_d Z order generic a p) : (N).IsOrdinal p := by
    let φ : Formula 1 1 := KP.ord0_m .newest
    let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
    let σ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
    exact (KP.ord0_sat_l s σ .newest).mp
      ((ft_project_elementary_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic
        φ (by decide) ρ σ (fun _ => ip)).mpr ((KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mpr oa))
  obtain_dep ⟨d,gd⟩ := generic.inhabited
  have oE (a : M.Domain) (oa : M.IsOrdinal a) : (E).IsOrdinal (e a) :=
    image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z generic) oa
  obtain_dep ⟨β,oβ,su⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oα
  obtain_dep ⟨u,iu⟩ := ft_image_total_l Z order generic β
  obtain_dep ⟨θ,W,jW,dθ,reg,rW,image,hu,_⟩ := ct_rank_pair_cover_l zC hw woodin carrier order generic u u
  obtain_dep ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic
    e ei ef ground dθ reg rW image
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
    exact stat.2.2.1
  have βW := (ft_image_member_l Z order generic ne iu image).mp hu
  obtain_dep ⟨dV,D,S,un,_⟩ := ((carrier d).mp (generic.proper d gd).1).1
  have dW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) d dV
  obtain_dep ⟨H,h,readH⟩ := ct_constant_table_l zC order generic e ZE ei ef reg.isLimitOrdinal rW βW dW gd un qu is
  have trace (a y : (E).Domain) (ay : Rd_entry_d a y H) :
      ∃ b p, M.mem b β ∧ e b = a ∧ Ft_image_d Z order generic b p ∧ π p = y := by
    obtain ⟨b,hb,rfl⟩ := (ef β a).mp (h.bound_l ay).1
    obtain_dep ⟨p,ip,py⟩ := readH b y ay
    exact_pack ⟨b,p,hb,rfl,ip,(copies p).unique_l zC order generic e ZE
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fun r hr => (fw r hr).imp fun _ hy => hy.2,bk,py⟩⟩
  have oVal {a y : (E).Domain} (ay : Rd_entry_d a y H) : (E).IsOrdinal y := by
    obtain_dep ⟨b,p,hb,_,ip,rfl⟩ := trace a y ay
    exact (abs p).mp (old b (oβ.mem hb) p ip)
  have mono {a b v w : (E).Domain} (av : Rd_entry_d a v H) (bw : Rd_entry_d b w H) (ab : (E).mem a b) :
      (E).mem v w := by
    obtain_dep ⟨c,p,_,rfl,ip,rfl⟩ := trace a v av
    obtain_dep ⟨d,t,_,rfl,it,rfl⟩ := trace b w bw
    have cd := (image_member_l e ei ef).mp ab
    exact (image_member_l π pi pf).mpr ((ft_image_member_l Z order generic ne ip it).mpr cd)
  let η : Env (E) 1 := ⟨fun _ => H,fun _ => H⟩
  let ψ : Formula 1 2 := .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2))
    (.neg (Formula.subset (.bound 1) .newest)))
  let φ : UnarySchema 1 := { code := closedₛ[by decide] ψ }
  have law a : φ.denote η a ↔ ∃ y, Rd_entry_d a y H ∧ ¬ (E).MemberSubset a y := by
    simp only [φ,ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l ZE.1,Formula.satisfies_neg_iff,Formula.satisfies_subset_iff]; rfl
  obtain_dep ⟨F,sep⟩ := ZF.separation_exists_d ZE φ η (e β)
  have bound (a y : (E).Domain) (ay : Rd_entry_d a y H) : (E).MemberSubset a y := by
    classical
    by_cases bad : (E).MemberSubset a y
    · exact bad
    exfalso
    have aF := (sep a).mpr ⟨(h.bound_l ay).1,(law a).mpr ⟨y,ay,bad⟩⟩
    obtain_dep ⟨b,bF,min⟩ := KP.mem_minimal_exists_d k ⟨a,aF⟩
    obtain_dep ⟨hb,fail⟩ := (sep b).mp bF
    obtain_dep ⟨w,bw,no⟩ := (law b).mp fail
    apply no
    intro c cb
    have hc := (oE β oβ).transitive b hb c cb
    obtain_dep ⟨v,_,cv⟩ := h.2.1 c hc
    have cv' : (E).MemberSubset c v := by
      by_cases hcv : (E).MemberSubset c v
      · exact hcv
      exact False.elim (min c ((sep c).mpr ⟨hc,(law c).mpr ⟨v,cv,hcv⟩⟩) cb)
    exact (ordinal_subset_cases_l k ((oE β oβ).mem hc) (oVal cv) cv').elim
      (fun h => h.symm ▸ mono cv bw cb)
      (fun h => (oVal bw).transitive v (mono cv bw cb) c h)
  obtain_dep ⟨y,_,ay⟩ := h.2.1 (e α) ((image_member_l e ei ef).mpr su.predecessor_mem)
  obtain_dep ⟨b,p,_,eb,ip,py⟩ := trace (e α) y ay
  have be := ei eb
  subst b
  have pr := (ft_image_eq_l Z order generic ne ip ir).mpr rfl
  have h := old α oα r ir
  exact ⟨h,(abs r).mp h,(pr ▸ py).symm ▸ bound (e α) y ay⟩

include hw woodin rank carrier in
/-- 原扩张中的每个序数都在同一个传递像内。 -/
theorem ct_ordinals_l
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
    {x : (E).Domain} (ox : (E).IsOrdinal x) : ∃ p, (N).IsOrdinal p ∧ π p = x := by
  let O := ct_order_l Z carrier order
  let ZE := preserves_zf_l O Z generic
  obtain_dep ⟨d,gd⟩ := generic.inhabited
  obtain_dep ⟨i,ic,_,_,ords⟩ := check_map_ordinals_l O Z generic gd
  obtain_dep ⟨α,oα,ex⟩ := (ords x).mp ox
  have eq := ((gval_check_map_l O Z generic gd i ic α (i α)).mpr rfl).unique_l O Z generic (ground α)
  obtain_dep ⟨r,ir⟩ := ft_image_total_l Z order generic α
  obtain_dep ⟨h,hr,bound⟩ := ct_ordinal_dominates_l zC hw woodin rank carrier
    order generic e ei ef ground π pi pf copies oα ir
  have xeq := eq.symm.trans ex
  rcases ordinal_subset_cases_l (ZF.modelsKP ZE) (xeq.symm ▸ ox) hr bound with same | below
  · exact ⟨r,h,same.symm.trans xeq⟩
  · obtain_dep ⟨p,pr,px⟩ := (pf r x).mp (xeq ▸ below)
    exact ⟨p,h.mem pr,px⟩

include hw woodin rank carrier in
/-- 若地面秩层的大小严格小于正则高度，则该层中常值序数的全部塔像
    都低于原扩张中的检查高度。塔偏序也由同一个大小界控制。 -/
theorem ct_rank_height_bound_l
    (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
    {θ W κ μ : M.Domain} (dθ : M.mem δ θ) (reg : M.IsRegularCardinal I θ)
    (rW : V_d I θ W) (wκ : M.mem ω κ) (regκ : M.IsRegularCardinal I κ)
    (μκ : M.mem μ κ) (smallW : M.CardinalLessOrEqual I W μ) :
    let ZE := preserves_zf_l (ct_order_l Z carrier order) Z generic
    (E).IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (e κ) ∧
    ∀ α, M.mem α θ → ∀ p, Ft_image_d Z order generic α p → (E).mem (π p) (e κ) := by
  let O := ct_order_l Z carrier order
  let CE := preserves_zfc_l O zC generic
  let ZE := ZFC.models_zf_l CE
  let k := ZF.modelsKP ZE
  let J := kp_pair_l k
  have sub : M.MemberSubset P W :=
    fun a ha => ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) _ ((carrier a).mp ha).1.1
  obtain_dep ⟨b,gb⟩ := generic.inhabited
  obtain_dep ⟨k₀,checks,_,_⟩ := check_map_l O Z generic gb
  have ck a t (at₀ : Check_d M b a t) : Qval_d M P R P G t (e a) := by
    have eq := ((gval_check_map_l O Z generic gb k₀ checks a (k₀ a)).mpr rfl).unique_l O Z generic (ground a)
    exact eq ▸ checks a t at₀
  obtain_dep ⟨j,jinj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨h,hinj⟩ := smallW
  have eReg := small_regular_l O zC generic hw wκ μκ (ZF.exists_compositionInjection Z I jinj hinj)
    gb e ei ef ck regκ
  have hE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair k) e ei ef hinj
  obtain_dep ⟨jW,image⟩ := ft_image_total_l Z order generic W
  obtain_dep ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l zC hw woodin rank carrier order generic
    e ei ef ground dθ reg rW image
  have tr := ct_image_transitive_l zC hw rank carrier order generic (v_transitive_l I rW) image
  have sA : (E).MemberSubset A (e W) := fun x hx => by
    obtain ⟨r,hr,rfl⟩ := (qu.representatives x).mp hx
    exact (image_member_l e ei ef).mpr hr.1
  obtain_dep ⟨v,vi⟩ := ZF.exists_inclusionInjection ZE J sA
  obtain_dep ⟨j',ji⟩ := ZFC.surjection_bound_l J CE (fn0_function_l k qu.function)
    (fun x hx => ((qu.range x).mp hx).imp fun a ax => ⟨(qu.function.bound_l ax).1,ax⟩)
  obtain_dep ⟨f',fi⟩ := ZFC.surjection_bound_l J CE (fn0_function_l k is.function) is.onto
  obtain_dep ⟨l,li⟩ := ZF.exists_compositionInjection ZE J fi ji
  obtain_dep ⟨l',li'⟩ := ZF.exists_compositionInjection ZE J li vi
  obtain_dep ⟨m,mi⟩ := ZF.exists_compositionInjection ZE J li' hE
  have ne (a : M.Domain) (ha : G a) : ∃ x, M.mem x a := by
    obtain_dep ⟨_,_,_,_,stat⟩ := ((carrier a).mp (generic.proper a ha).1).1
    exact stat.2.2.1
  refine ⟨eReg,fun α αθ p ip => ?_⟩
  obtain_dep ⟨_,ord,_⟩ := ct_ordinal_dominates_l zC hw woodin rank carrier order generic
    e ei ef ground π pi pf copies (reg.isCardinal.1.mem αθ) ip
  have pW := (ft_image_member_l Z order generic ne ip image).mpr (ZF.v_ordinal_mem_l I Z rW αθ)
  obtain_dep ⟨v,vU,pv⟩ := fw p pW
  have eq := (copies p).unique_l zC order generic e ZE
    ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fun r hr => (fw r hr).imp fun _ h => h.2,bk,pv⟩
  have hsub : (E).MemberSubset (π p) U := fun x hx => is.transitive v vU x (eq ▸ hx)
  have bound : (E).CardinalLessOrEqual J (π p) (e μ) := by
    obtain_dep ⟨p',ip'⟩ := ZF.exists_inclusionInjection ZE J hsub
    exact ZF.exists_compositionInjection ZE J ip' mi
  have μeκ := (image_member_l e ei ef).mpr μκ
  rcases eReg.isCardinal.1.trichotomy ZE.1 ord (KP.difference_exists_d k)
    (KP.intersection_exists_d k (e κ) (π p)) with same | small | below
  · have eq := ZE.1.eq_of_same_members _ _ same
    exact (eReg.isCardinal.2 (e μ) μeκ (ZF.equinumerous_of_cardinalLessOrEqual ZE J
      (ZF.exists_inclusionInjection ZE J (eReg.isCardinal.1.transitive.memberSubset μeκ)) (eq.symm ▸ bound))).elim
  · obtain_dep ⟨s,si⟩ := ZF.exists_inclusionInjection ZE J (ord.transitive.memberSubset small)
    obtain_dep ⟨i,ii⟩ := bound
    exact (eReg.isCardinal.2 (e μ) μeκ (ZF.equinumerous_of_cardinalLessOrEqual ZE J
      (ZF.exists_inclusionInjection ZE J (eReg.isCardinal.1.transitive.memberSubset μeκ))
      (ZF.exists_compositionInjection ZE J si ii))).elim
  · exact below

end YesMetaZFC.SetTheory.Stationary
