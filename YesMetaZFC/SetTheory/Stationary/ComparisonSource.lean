import YesMetaZFC.SetTheory.Stationary.ComparisonLift
import YesMetaZFC.SetTheory.Stationary.CountableSharpGoodClubInstance
open scoped YesMetaZFC.Tactic.Slim

/-! # 比较查询使用的传递壳和反坍塌图

由同一上方不可达秩层取壳，指定参数 A 在壳中有原像 a。
全部小偏序子集留在这个壳中，壳内接受的强迫符号因而可在外层直接核对。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Mq_source_d (ω P Q A X c R a V : M.Domain) : Prop where
  clock : M.IsOmega ω
  order : Cond_order_d M P Q P
  trans : M.TransitiveSet X
  model : Smem_d I c X R
  theory : Zc_model_d I ω c X R
  parameter : M.mem a X
  small : M.MemberSubset V X
  conditions : M.mem P V
  relation : M.mem Q V
  numbers : M.mem ω V
  lower : M.TransitiveSet V
  subsets : ∀ B, M.MemberSubset B P → M.mem B X
  upper : ∃ d W S f, M.TransitiveSet W ∧ Smem_d I d W S ∧ Zc_model_d I ω d W S ∧
    Smap_d I ω c d X W f ∧ (∀ x, M.mem x V → Rd_entry_d x x f) ∧ Rd_entry_d a A f

variable {ω P Q A X c R a V : M.Domain}

theoremₛ mq_source_l (CM : M.Models ZFC) {δ Vδ χ m W}
    (hw : M.IsOmega ω) (O : Cond_order_d M P Q P)
    (wχ : M.mem ω χ) (rχ : M.IsRegularCardinal I χ) (sχ : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (pV : M.mem P V) (qV : M.mem Q V)
    (cd : M.IsCardinal I δ) (rd : V_d I δ Vδ) (χδ : M.mem χ δ)
    (χm : M.mem χ m) (regm : M.IsRegularCardinal I m) (strm : M.IsStrongLimitCardinal I m)
    (rankm : V_d I m W) (aw : M.mem A W) :
    ∃ X c R a, M.mem X Vδ ∧ Mq_source_d Z ω P Q A X c R a V := by
  obtain ⟨X,c,R,d,S,a,f,sub,_,_,xv,tr,src,dst,tx,tw,map,_,_,ax,fix,read⟩ :=
    ct_parameter_hull_l CM hw wχ rχ sχ rV cd rd χδ χm regm strm rankm aw
  exact ⟨X,c,R,a,xv,hw,O,tr,src,tx,ax,sub,pV,qV,ZF.v_ordinal_mem_l I Z rV wχ,v_transitive_l I rV,
    fun B h => sub B (v_subset_mem_l I rV pV h),d,W,S,f,v_transitive_l I rankm,dst,tw,map,fix,read⟩

variable {E : Structure.{v}} (ZE : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
include ei ef

/-- 若实际壳已坍塌回检查像，其名字见证不能在扩张里给出错误答案。 -/
theoremₛ Mq_source_d.correct_l (src : Mq_source_d Z ω P Q A X c R a V) :
    ¬ Mq_counter_d ZE (e X) (e P) (e Q) (e ω) (e a) (e A) := by
  obtain ⟨d,W,S,f,wt,dst,zw,map,fix,aa⟩ := src.upper
  let H := smdl_structure_l I (R := R) src.model.1.2.1
  let K := smdl_structure_l I (R := S) dst.1.2.1
  have old := ZFC.models_zf_l (src.theory.native_l I Z src.clock)
  have k := ZF.modelsKP Z
  have ke := ZF.modelsKP ZE
  have src' := image_smem_l e ei ef k ke dst
  let B := smdl_structure_l J (R := e S) src'.1.2.1
  have native : B.Models ZFC := image_smdl_models_l e ei ef k ke dst.1 (zw.native_l I Z src.clock)
  have tr := image_transitive_l e ef wt
  obtain ⟨l,_,onto,moved,rel⟩ := image_smdl_iso_l e ei ef k ke dst.1
  have total (x : H.Domain) : ∃ y : K.Domain, Rd_entry_d x.val y.val f := by
    obtain ⟨y,hy,xy⟩ := map.1.1.2.2 _ x.property
    exact ⟨⟨y,hy⟩,xy⟩
  obtain ⟨h,hf⟩ := Classical.axiomOfChoice total
  let g : H.Domain → B.Domain := l ∘ h
  have elem : Pe_d g := fun φ hc ρ =>
    (smap_source_l I Z src.clock src.model.1 dst.1 map φ hc ρ (image_env_l h ρ)
      (fun i => hf (ρ.bound i))).trans (formula_image_l l onto rel φ (image_env_l h ρ))
  have fixed (x : H.Domain) (xV : M.mem x.val V) : (g x).val = e x.val :=
    (moved (h x)).trans (congrArg e (map.1.1.1.2 _ _ _ (hf x) (fix _ xV)))
  let w : H.Domain := ⟨ω,src.small _ src.numbers⟩
  let p : H.Domain := ⟨P,src.small _ src.conditions⟩
  let q : H.Domain := ⟨Q,src.small _ src.relation⟩
  let b : H.Domain := ⟨a,src.parameter⟩
  have ea : (g b).val = e A := (moved (h b)).trans (congrArg e (map.1.1.1.2 _ _ _ (hf b) aa))
  have ew : (g w).val = e ω := fixed w src.numbers
  have ep : (g p).val = e P := fixed p src.conditions
  have eq : (g q).val = e Q := fixed q src.relation
  have op : Cond_order_d H p q p := image_cond_order_reflect_l (ZF.modelsKP old) Z.1 Subtype.val
    (fun _ _ e => Subtype.ext e) (smem_full_l I src.model src.trans) src.order
  have ob := em_order_l old.1 native.1 g elem op
  rintro ⟨F,x,coded,fx,failure⟩
  have code : Gset_d (g p).val (g q).val (g p).val (e W) F := by
    rw [ep,eq]
    exact mq_filter_l Z e ei ef src.subsets coded
  have truth s (claim : Mq_claim_d s (e X) (e P) (e Q) (e ω) (e a) F x) :
      if s then Mq_query_d ZE (e ω) (e A) x else ¬ Mq_query_d ZE (e ω) (e A) x := by
    have lift := mq_lift_l Z ZE e ei ef src.model src.trans src' tr old.1 native.1 g elem p q w b ew
      (fun x v => fixed x (v.elim (src.lower P src.conditions x.val) (src.lower ω src.numbers x.val)))
      coded claim
    have clock := image_omega_kp_l e ei ef Z ke src.clock
    have ans := mq_claim_truth_l ZE src' tr native (g w) (g b) (g p) (g q) (ew.symm ▸ clock) ob code
      (ew.symm ▸ fx) lift
    rwa [ew,ea] at ans
  rcases failure with ⟨h,no⟩ | ⟨h,yes⟩
  · exact no (truth true h)
  · exact truth false h yes

end YesMetaZFC.SetTheory.Stationary
