import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwoFilters
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.FilterBranch
open scoped YesMetaZFC.Tactic.Slim

/-! # 从坍缩滤子逐位读取实数

先在有限条件上逐字母应用固定的 δ 到 ω 映射。滤子的每个有限前缀
都用同一张表读取。泛型中的前缀和地面滤子的并图服从同一方程。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ P R : M.Domain} (hw : M.IsOmega ω) (space : Fseq_space_d I ω δ P)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
variable {L h : M.Domain} (fh : Fn0_d δ ω h)
    (lab : ∀ p t, Rd_entry_d p t L ↔ ∃ n, M.mem n ω ∧ Fn0_d n δ p ∧ Cp0_d n δ ω p h t)

include hw space fh in
theoremₛ mf_labels_l : ∃ L, ∀ p t, Rd_entry_d p t L ↔
    ∃ n, M.mem n ω ∧ Fn0_d n δ p ∧ Cp0_d n δ ω p h t := by
  let k := ZF.modelsKP Z
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtainₛ (point) L,fn,read := ⟪p ∈ P ↦ t ∈ F | ∃ n ∈ ω, Fn0_d(n,δ,p) ∧ Cp0_d(n,δ,ω,p,h,t)⟫ using I
  case value =>
    intro p hp
    obtain ⟨n,hn,fp⟩ := (space _).mp hp
    have pf := fn0_of_function_l k fp
    obtain ⟨t,cp⟩ := cp0_exists_l k pf fh
    refine ⟨t,(words _).mpr ⟨n,hn,fn0_function_l k cp.1⟩,⟨n,hn,pf,cp⟩,?_⟩
    rintro r ⟨m,_,pf',cr⟩
    obtain rfl := fp.2.1.eq Z.1 (fn0_function_l k pf').2.1
    exact cp0_unique_l Z.1 pf fh cp cr
  refine ⟨L,fun p t => (read _ _).trans ⟨And.right,?_⟩⟩
  rintro ⟨n,nw,fp,c⟩
  exact ⟨(space p).mpr ⟨n,nw,fn0_function_l k fp⟩,n,nw,fp,c⟩

include hw space order in
/-- 条件滤子只要触及每个位置，就有每一个长度的精确前缀。 -/
theoremₛ mf_full_l {H : M.Domain → Prop} (sub : ∀ p, H p → M.mem p P)
    (weaken : ∀ p q, H p → M.mem q P → Entry_d M p q R → H q)
    (long : ∀ i, M.mem i ω → ∃ q, H q ∧ ∃ a, Rd_entry_d i a q) :
    ∀ n, M.mem n ω → ∃ p, H p ∧ Fn0_d n δ p := by
  intro n hn
  obtain ⟨q,hq,a,na⟩ := long n hn
  obtain ⟨m,mw,fq⟩ := (space _).mp (sub q hq)
  have nm := ((hw.isOrdinal (ZF.modelsKP Z)).mem mw).transitive.memberSubset (fq.input_mem_of_pairMember na)
  letₛ p := ⟪q ↾ n⟫ using I
  have fp := hp.isSetFunctionFromTo fq nm
  have pp := (space _).mpr ⟨n,hn,fp⟩
  exact ⟨p,weaken q p hq pp ((order _ _).mpr ⟨sub _ hq,pp,(ds_restrict_iff_l I fp fq.1).mp hp⟩),
    fn0_of_function_l (ZF.modelsKP Z) fp⟩

include hw space order fh lab in
theoremₛ mf_read_l {H} (filter : Ul_filter_d P R H)
    (long : ∀ i, M.mem i ω → ∃ q, M.mem q H ∧ ∃ a, Rd_entry_d i a q) :
    ∃ x, Fn0_d ω ω x ∧ Ul_read_d ω L H x ∧ ∀ p i a b, M.mem p H →
      Rd_entry_d i a p → Rd_entry_d a b h → Rd_entry_d i b x := by
  let k := ZF.modelsKP Z
  have full := mf_full_l CM hw space order (H := fun p => M.mem p H) filter.1
    (fun p q hp => filter.2.2.1 p hp q) long
  have agree (p q : M.Domain) (hp : M.mem p H) (hq : M.mem q H) : Tr_agree_d p q := by
    obtain ⟨r,hr,rp,rq⟩ := filter.2.2.2 p hp q hq
    obtain ⟨_,_,fr⟩ := (space _).mp (filter.1 _ hr)
    intro i a b ia ib
    exact fr.1.2 i a b (ia.elim fun v h => ⟨v,h.1,((order _ _).mp rp).2.2 _ h.2⟩)
      (ib.elim fun v h => ⟨v,h.1,((order _ _).mp rq).2.2 _ h.2⟩)
  have tree : Tree_d P P := ⟨fun _ h => h,fun _ _ _ h _ => h⟩
  obtain ⟨g,fg,_,push⟩ := tr_branch_union_l Z hw space tree filter.1 full agree
  have gf := fn0_of_function_l k fg
  obtain ⟨x,cp⟩ := cp0_exists_l k gf fh
  have value p i a b (hp : M.mem p H) (ia : Rd_entry_d i a p) (ab : Rd_entry_d a b h) :
      Rd_entry_d i b x := (cp.value_l gf fh (ia.elim fun v h => ⟨v,h.1,push _ hp _ h.2⟩)).mpr ab
  have cut {p t n} (hp : M.mem p H) (fp : Fn0_d n δ p) (pt : Cp0_d n δ ω p h t) : M.MemberSubset t x := by
    intro v hv
    obtain ⟨i,hi,b,_,ib⟩ := pt.1.1 v hv
    obtain ⟨a,_,ia⟩ := fp.2.1 i hi
    obtain ⟨w,wb,wx⟩ := value p i a b hp ia ((pt.value_l fp fh ia).mp ⟨v,ib,hv⟩)
    exact kpair_unique_l M Z.1 wb ib ▸ wx
  refine ⟨x,cp.1,fun n hn t ft => ⟨?_,?_⟩,value⟩
  · intro tx
    obtain ⟨p,hp,fp⟩ := full _ hn
    obtain ⟨u,pu⟩ := cp0_exists_l k fp fh
    have single := (fn0_function_l k cp.1).1
    have eq := ((ds_restrict_iff_l I (fn0_function_l k pu.1) single).mpr (cut hp fp pu)).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l k ft) single).mpr tx)
    exact ⟨p,hp,(lab _ _).mpr ⟨n,hn,fp,eq ▸ pu⟩⟩
  · rintro ⟨p,hp,pt⟩
    obtain ⟨_,_,fp,comp⟩ := (lab _ _).mp pt
    exact cut hp fp comp

include hw space order fh lab in
theoremₛ mf_samples_l (ne : ∃ x, M.mem x δ) (O : Cond_order_d M P R P)
    {G} (gen : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a)) :
    ∃ x, Fn0_d (e ω) (e ω) x ∧ Tr_samples_d Z e ω L x := by
  let E := extension_l M Z P R P G
  let ZE := preserves_zf_l O Z gen
  let k := ZF.modelsKP ZE
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,check,_,_⟩ := check_map_l O Z gen hb
  have eq := funext fun a => (gval_check_map_l O Z gen hb j check a (e a)).mp (ground a)
  subst j
  obtain ⟨g,fg,_,read⟩ := fseq_generic_surjection_l Z hw space order gen O ne hb e ei ef check
  have gf := fn0_of_function_l k fg
  have hf : Fn0_d (e δ) (e ω) (e h) := by
    transferₛ from fh via e using [Z.1,ZE.1,fn0_delta_l] reading fn0_sat_l
  obtain ⟨x,cp⟩ := cp0_exists_l k gf hf
  have full := mf_full_l CM hw space order (H := G) (fun p gp => (gen.proper p gp).1)
    gen.upward (fun i hi => fseq_generic_input_l Z hw space order gen ne hi)
  refine ⟨x,cp.1,fun n hn => ?_⟩
  obtain ⟨p,gp,fp⟩ := full _ hn
  obtain ⟨t,pt⟩ := cp0_exists_l (ZF.modelsKP Z) fp fh
  refine ⟨t,p,pt.1,gp,(lab _ _).mpr ⟨n,hn,fp,pt⟩,fun v hv => ?_⟩
  obtain ⟨w,wt,rfl⟩ := (ef _ _).mp hv
  obtain ⟨i,hi,c,_,ic⟩ := pt.1.1 w wt
  obtain ⟨a,_,ia⟩ := fp.2.1 i hi
  have ac := (pt.value_l fp fh ia).mp (show Rd_entry_d i c t from ⟨w,ic,wt⟩)
  have ac' := (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 _ _ _).mp ac
  have ia' := (read (e i) (e a)).mpr ⟨p,gp,i,a,ia,rfl,rfl⟩
  obtain ⟨u,hc,ux⟩ := (cp.value_l gf hf ia').mpr ac'
  exact kpair_unique_l E ZE.1 hc (image_kpair_l e ef ic) ▸ ux

end YesMetaZFC.SetTheory.LargeCardinal
