import YesMetaZFC.SetTheory.InnerModel.Relative.MeasurableLayer
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured
import YesMetaZFC.Model.SetTheory.EM.RelativeWitness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerInaccessible

/-! # 临界点控制所用实数的正规测度蓝图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 用一个实际可测基数构造单个实数的全长度良基蓝图，并在原源的每个种子子集上
    同时得到实际解释和全公式初等性。原尾部齐化保留在同一张决定表上。 -/
theorem cl_real_measured_l {ω x B S κ : M.Domain} (hw : M.IsOmega ω)
    (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x) (tc : Tc_d B S)
    (meas : Measurable_d I κ) :
    ∃ X, Ja_value_d S κ X ∧ (∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a) ∧
      ∃ c R U H e Cw Sw T Dw K Cf Q S₀ P Tf J A F Δ,
        ∃ src : Smem_d I c X R, ∃ weak : Wsk_d I ω c X B Cw Sw T Dw K,
        ∃ family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A F,
        ∃ bp : Bp_set_d I ω c X B B H J Δ, ∃ ind : Mc_indiscernible_d I ω c X B B H,
        ∃ tr : M.TransitiveSet X, ∃ below : M.MemberSubset κ X, ∃ seed : M.MemberSubset B X,
        ∃ nx : Nonempty {x // M.mem x X}, ∃ s : (rt_model_l X nx).Domain,
          s.val = S ∧ (∀ y : (rt_model_l X nx).Domain, La_d s y) ∧ (rt_model_l X nx).Models ZFC ∧
          M.CardinalLessOrEqual I B ω ∧
          Nm_measure_d κ U ∧ M.mem H U ∧ M.IsSetBijectionFromTo I e κ H ∧ M.IsIncreasingOrdinalSequence I e κ ∧
          (∀ b, M.mem b H → ∃ Y, Ja_value_d S b Y ∧ (∀ a, M.mem a b ↔ M.mem a Y ∧ M.IsOrdinal a) ∧
            ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC) ∧
          Ep_ready_d I ω κ c X B B H ∧ Cr_long_d CM ω B (fun a => M.mem a Δ) ∧
          ∀ L, ∀ sub : M.MemberSubset L H,
            let ext := smem_ext_l I src.1 src.2 tr Z.1
            let Γ := bq_structure_l Z hw meas.1.1 src.1 below seed weak ext family bp ind sub
            let v := bq_realize_l Z hw meas.1.1 src.1 below seed weak ext family bp ind sub
            Γ.Models ZFC ∧ ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
              ∀ (ρ : Env Γ n) (τ : Env (rt_model_l X nx) n),
                (∀ i, Wt_value_d I K bp_seed_l (v (ρ.bound i)) (τ.bound i).val) →
                (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) := by
  let kp := ZF.modelsKP Z
  let k := ZF.models_kpi_l Z
  let oκ := meas.1.1
  have realB y (hy : M.mem y B) : Fn0_d ω ω y := (single y).mp hy ▸ real
  obtain_dep ⟨w,_,hw₀,wκ,_⟩ := meas.2
  have eq := Z.1.eq_of_same_members w ω (fun a => ⟨hw₀.2 ω hw.1 a,hw.2 w hw₀.1 a⟩)
  have wκ : M.mem ω κ := eq ▸ wκ
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I CM
  obtain_dep ⟨X,lev,cut,nx,zX,s,sS,all⟩ := ja_inaccessible_layer_l CM hw tc realB wκ reg strong
  have tr := ja_transitive_l S k tc.1 lev
  have below : M.MemberSubset κ X := fun y hy => ((cut y).mp hy).1
  have bx := ja_seed_l S k lev B tc.2.1
  have seed : M.MemberSubset B X := fun y hy => tr B bx y hy
  have cover := ja_rt_singleton_ob_l Z hw real single tc tr zX (below ω wκ) bx s sS all
  obtain_dep ⟨c,R,p,mem⟩ := smdl_membership_l I Z ⟨B,bx⟩
  let src : Smem_d I c X R := ⟨p,mem⟩
  obtain_dep ⟨f,fi⟩ := ZF.exists_identityBijection Z I ω
  have inf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,⟨f,fi.1⟩⟩
  obtain_dep ⟨a,ha,haω⟩ := hw.1.1
  obtain_dep ⟨q,hq,spec⟩ := ZF.exists_constantFunction Z I (source := B) haω
  have small : M.CardinalLessOrEqual I B ω := ⟨q,hq,fun u v _ uv vv =>
    ((single u).mp (hq.input_mem_of_pairMember uv)).trans ((single v).mp (hq.input_mem_of_pairMember vv)).symm⟩
  obtain_dep ⟨U,H₀,_,Cf,Q,S₀,P,Tf,J,A,F,Δ,measure,large₀,_,_,ind₀,family,bp₀,ready₀⟩ :=
    bp_measurable_ready_l (ZFC.models_zfdc_l CM) I hw meas wκ (c := c) (X := X) (u := B) inf small
  obtain_dep ⟨Y,largeY,points,_⟩ := nm_inaccessible_reflect_l CM hw wκ reg strong measure.ultra
    measure.nonprincipal measure.complete measure.normal
  obtain_dep ⟨H,hH⟩ := KP.intersection_exists_d kp H₀ Y
  have large := FilterZF.inter_mem_d measure.ultra.1 large₀ largeY hH
  have mono : M.MemberSubset H H₀ := fun y hy => ((hH y).mp hy).1
  have ind : Mc_indiscernible_d I ω c X B B H := by
    intro a l F r i j s f g ha hi hj hs hf hg fi gi
    exact ind₀ a l F r i j s f g ha hi hj hs (hf.mono_target_l mono) (hg.mono_target_l mono) fi gi
  obtain ⟨D,bp₁⟩ := bp_exists_l I Z ω c X B B H J
  have hD := bp_same_measure_eq_l Z hw oκ (oκ.transitive ω wκ) measure.ultra measure.nonprincipal measure.complete
    large₀ large family bp₀ bp₁ ind₀ ind
  have bp : Bp_set_d I ω c X B B H J Δ := hD.symm ▸ bp₁
  obtain_dep ⟨C₁,T₁,A₁,o,p₁,W,codes,labels,alphabet,words,hom⟩ := ready₀
  have ready : Ep_ready_d I ω κ c X B B H := by
    refine_pack ⟨C₁,T₁,A₁,o,p₁,W,codes,labels,alphabet,words,⟨?_,?_⟩⟩
    · intro h n k l w hh hn hl hw add s t hs ht
      exact hom.reg h n k l w hh hn hl hw add s t ⟨hs.1.mono_target_l mono,hs.2⟩ ⟨ht.1.mono_target_l mono,ht.2⟩
    · intro h n k m l w hh hn hl hw add sum s t hs ht
      exact hom.eq h n k m l w hh hn hl hw add sum s t ⟨hs.1.mono_target_l mono,hs.2⟩ ⟨ht.1.mono_target_l mono,ht.2⟩
  obtain_dep ⟨e,en,inc⟩ := nm_large_enumeration_l I Z oκ measure.ultra measure.nonprincipal measure.complete large
  obtain_dep ⟨Cw,Sw,T,Dw,K,weak⟩ := wsk_exists_l I Z hw c bx
  have cap := measure.ultra.1.1 H large
  have hx : M.MemberSubset H X := fun y hy => below y (cap y hy)
  have levels b (hb : M.mem b H) : ∃ Y, Ja_value_d S b Y ∧ (∀ a, M.mem a b ↔ M.mem a Y ∧ M.IsOrdinal a) ∧
      ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC := by
    obtain_dep ⟨_,wb,rb,sb⟩ := (points b).mp ((hH b).mp hb).2
    obtain_dep ⟨Y,lev,cut,ny,zY,s,sS,all⟩ := ja_inaccessible_layer_l CM hw tc realB wb rb sb
    have tr := ja_transitive_l S k tc.1 lev
    have bY := ja_seed_l S k lev B tc.2.1
    have cover := ja_rt_singleton_ob_l Z hw real single tc tr zY ((cut ω).mp wb).1 bY s sS all
    exact ⟨Y,lev,cut,ny,ja_ob_zfc_l zY ⟨B,bY⟩ cover⟩
  have long : Cr_long_d CM ω B (fun a => M.mem a Δ) :=
    ⟨Cw,T,weak.codes,weak.labels,fun α oa =>
      ⟨bl_types_l Z hw oκ oa src tr weak seed hx cap family bp ind wκ en.1.1 inc,
        bl_blueprint_rank_l CM hw reg.isCardinal wκ oa en.1.1 inc src tr weak seed hx cap family bp ind⟩⟩
  exact_pack ⟨X,lev,cut,c,R,U,H,e,Cw,Sw,T,Dw,K,Cf,Q,S₀,P,Tf,J,A,F,Δ,src,weak,family,bp,ind,tr,below,seed,nx,s,
    sS,all,ja_ob_zfc_l zX ⟨B,bx⟩ cover,small,measure,large,en,inc,levels,ready,long,fun L sub =>
      bq_singleton_elementary_l Z hw oκ src tr below seed weak family bp ind sub single zX cover⟩

end YesMetaZFC.SetTheory.Pmax
