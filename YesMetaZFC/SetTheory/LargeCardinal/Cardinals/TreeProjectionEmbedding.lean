import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.RealTrace

/-! # 初等映射保持传递模型树的外部投影 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 沿实际初等图逐个搬运树内有限初段，所得外部枝保留原实数坐标。
    初段长度取背景内部的全部自然数。 -/
theorem Tp_projection_d.smap_l {ω c d X R Y S j A A' F F' T T' x : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (wX : M.mem ω X) (aa : Rd_entry_d A A' j) (tt : Rd_entry_d T T' j)
    (space : Fseq_space_d I ω A F) (space' : Fseq_space_d I ω A' F')
    (p : Tp_projection_d I ω ω A F T x) : Tp_projection_d I ω ω A' F' T' x := by
  obtain_dep ⟨q,fq,branch,proj⟩ := p
  have nat := map.natural_l Z hw tx ty src dst wX
  obtain_dep ⟨f,cut⟩ := ZF.exists_restriction Z I j A
  have typed := cut.isSetFunctionFromTo map.1.1 (tx A (map.1.1.input_mem_of_pairMember aa))
  have into {u v} (uv : Rd_entry_d u v f) : M.mem v A' := by
    obtain_dep ⟨ha,h⟩ := (cut.2 u v).mp uv
    exact (map.member_l I Z hw src dst h aa).mp ha
  have fn : M.IsSetFunctionFromTo I f A A' :=
    fn0_function_l (ZF.modelsKP Z) ((fn0_of_function_l (ZF.modelsKP Z) typed).retarget_l (fun _ _ => into))
  obtain_dep ⟨q',fq',rec⟩ := ZF.fseq_compose_l I Z fn fq
  refine ⟨q',fq',?_,proj.1,?_⟩
  · apply (tree_branch_l I Z hw space' fq').mpr
    intro n hn
    obtain_dep ⟨s,hs,rs⟩ := (tree_branch_l I Z hw space fq).mp branch n hn
    obtain_dep ⟨t,_,st⟩ := map.1.1.2.2 s (tx T (map.1.1.input_mem_of_pairMember tt) s hs)
    have small := hw.transitive (ZF.modelsKP Z) n hn
    have fs := rs.isSetFunctionFromTo fq small
    have ft := fn0_function_l (ZF.modelsKP Z) ((map.function_l Z hw tx ty src dst (nat n hn) aa st).mp
      (fn0_of_function_l (ZF.modelsKP Z) fs))
    refine ⟨t,(map.member_l I Z hw src dst st tt).mp hs,(ds_restrict_iff_l I ft fq'.1).mpr ?_⟩
    intro p hp
    obtain_dep ⟨i,v,code⟩ := ft.1.1 p hp
    have iv : Rd_entry_d i v t := ⟨p,code,hp⟩
    have hi := ft.input_mem_of_pairMember iv
    obtain_dep ⟨u,hu,iu⟩ := fs.2.2 i hi
    obtain_dep ⟨v',_,uv'⟩ := fn.2.2 u hu
    have iv' := (map.entry_l Z hw tx ty src dst (nat i (small i hi)) ((cut.2 u v').mp uv').2 st).mp iu
    have eq := ft.1.2 i v' v iv' iv
    obtain_dep ⟨p',code',hp'⟩ := (rec.2 i v).mpr ⟨u,((rs.2 i u).mp iu).2,eq ▸ uv'⟩
    exact kpair_unique_l M Z.1 code' code ▸ hp'
  · intro i a
    have push {a} (ia : Rd_entry_d i a x) : ∃ v b, Rd_entry_d i v q' ∧ KPair_d M v a b := by
      obtain_dep ⟨u,b,iu,pair⟩ := (proj.2 i a).mp ia
      have ua := fq.output_mem_of_pairMember iu
      have uX := tx A (map.1.1.input_mem_of_pairMember aa) u ua
      have bX : M.mem b X := by
        obtain_dep ⟨_,t,_,tb,ht⟩ := pair
        exact tx t (tx u uX t ((ht t).mpr (.inr rfl))) b ((tb b).mpr (.inr rfl))
      obtain_dep ⟨b',_,bb⟩ := map.1.1.2.2 b bX
      obtain_dep ⟨v,_,uv⟩ := fn.2.2 u ua
      exact ⟨v,b',(rec.2 i v).mpr ⟨u,iu,uv⟩,
        (map.kpair_l Z hw tx ty src dst ((cut.2 u v).mp uv).2 (nat a (proj.1.output_mem_of_pairMember ia)) bb).mp pair⟩
    refine ⟨push,?_⟩
    rintro ⟨v,b,iv,pair⟩
    obtain_dep ⟨a',_,ia'⟩ := proj.1.2.2 i (fq'.input_mem_of_pairMember iv)
    obtain_dep ⟨v',b',iv',pair'⟩ := push ia'
    have eq := fq'.1.2 i v' v iv' iv
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'

section

set_predicate Tp_chart_d / tp_chart_m (w H A F T) in M using Z.1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isCartesianProduct_iff(A,w,H) ∧
    fseq_space_sat_l(w,A,F) ∧ tree_sat_l(F,T)⟫

end

/-- 原字母、全部有限列及树作为一组参数沿初等图一起搬运。 -/
theorem Tp_chart_d.map_l {N : Structure.{v}} (ZN : N.Models ZF)
    {e : M.Domain → N.Domain} (el : Pe_d e) {w H A F T : M.Domain}
    (tree : Tp_chart_d Z w H A F T) : Tp_chart_d ZN (e w) (e H) (e A) (e F) (e T) := by
  let ρ : Env M 5 := ⟨fun i => [w,H,A,F,T].get i,fun _ => w⟩
  let η := image_env_l e ρ
  let φ := tp_chart_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have cl : φ.FreeClosed := tp_chart_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  exact (tp_chart_sat_l ZN η ..).mp ((el φ cl ρ).mp ((tp_chart_sat_l Z ρ ..).mpr tree))

/-- 传递模型中的树对模型内旧实数的投影判断，在背景中精确成立。
    反向使用实数截面树的实际秩。 -/
theorem Tp_chart_d.external_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (C : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC)
    {w H A F T : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (chart : Tp_chart_d (ZFC.models_zf_l C) w H A F T) (hw : M.IsOmega w.val) :
    Fseq_space_d I w.val A.val F.val ∧
    ∀ x : (smdl_structure_l I (R := R) src.1.2.1).Domain, Fn0_d w.val w.val x.val →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) w w A F T x ↔
        Tp_projection_d I w.val w.val A.val F.val T.val x.val) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ZN := ZFC.models_zf_l C
  let J := kp_pair_l (ZF.modelsKP ZN)
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  obtain_dep ⟨wn,pair,words,tree⟩ := chart
  refine ⟨image_fseq_l ZN Z Subtype.val inj full wn hw words,fun x fx => ?_⟩
  have fn := fn0_function_l (ZF.modelsKP ZN) ((smem_fn0_l I Z.1 src tr w w x).mpr fx)
  exact ⟨Tp_projection_d.image_l ZN Z Subtype.val inj full pair,
    tp_projection_reflect_l ZN Z Subtype.val inj full wn hw (ZFC.dc_l J C wn) pair words tree fn⟩

/-- 原模型拥有的实数被初等图固定，且树在该实数处的外部投影双向保持。 -/
theorem Tp_chart_d.real_image_l {ω c X R d Y S j : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (C : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC) (map : Smap_d I ω c d X Y j)
    {e : (smdl_structure_l I (R := R) src.1.2.1).Domain → (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (el : Pe_d e) (read : ∀ t, Rd_entry_d t.val (e t).val j)
    {w H A F T x : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (chart : Tp_chart_d (ZFC.models_zf_l C) w H A F T)
    (weq : w.val = ω) (fx : Fn0_d ω ω x.val) :
    Fseq_space_d I ω (e A).val (e F).val ∧
    (Tp_projection_d I ω ω A.val F.val T.val x.val ↔
      Tp_projection_d I ω ω (e A).val (e F).val (e T).val x.val) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let C' := map.native_models_l Z hw src.1 dst.1 C
  let ZL := ZFC.models_zf_l C
  let ZN := ZFC.models_zf_l C'
  let K := kp_pair_l (ZF.modelsKP ZL)
  let J := kp_pair_l (ZF.modelsKP ZN)
  have wX : M.mem ω X := weq ▸ w.property
  have wj := map.omega_l I Z hw tx ty src dst wX
  have w' : (e w).val = ω := map.1.1.1.2 ω _ ω (weq ▸ read w) wj
  have nat := map.natural_l Z hw tx ty src dst wX
  have fx' := fn0_function_l (ZF.modelsKP Z) fx
  have xj := map.fixed_function_l Z hw tx ty src dst wj nat wX x.property fx
    (fun _ _ h => nat _ (fx'.output_mem_of_pairMember h))
  have ex := map.1.1.1.2 x.val _ _ (read x) xj
  have right := (chart.map_l ZL ZN el).external_l Z dst ty C' (w'.symm ▸ hw)
  have left := chart.external_l Z src tx C (weq.symm ▸ hw)
  let ρ : Env L 5 := ⟨fun i => [w,A,F,T,x].get i,fun _ => w⟩
  let η := image_env_l e ρ
  let φ := tp_projection_m (.bound 0 : Term 5) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have cl : φ.FreeClosed := tp_projection_closed_l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have elem : Tp_projection_d K w w A F T x ↔ Tp_projection_d J (e w) (e w) (e A) (e F) (e T) (e x) :=
    (tp_projection_sat_l K ZL.1 ρ (.bound 0) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((el φ cl ρ).trans (tp_projection_sat_l J ZN.1 η (.bound 0) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  have h₀ := left.2 x (weq.symm ▸ fx)
  have h₁ := right.2 (e x) (w'.symm ▸ ex.symm ▸ fx)
  exact ⟨by simpa only [w'] using right.1, by simpa only [weq,w',ex] using h₀.symm.trans (elem.trans h₁)⟩

end YesMetaZFC.SetTheory.LargeCardinal
