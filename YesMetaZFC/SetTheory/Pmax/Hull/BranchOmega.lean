import YesMetaZFC.SetTheory.Pmax.Hull.BranchClosure
import YesMetaZFC.SetTheory.Pmax.Hull.Sigma1Replacement
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! # 同步坍塌中的共同第一不可数序数与代表函数闭性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def mb_hartogs_m {n} (κ ω : Term n) : Formula 1 n :=
  .conj (Formula.isOrdinal κ) (.forallE (.imp (Formula.isOrdinal .newest)
    (.iff (.mem .newest κ.weaken)
      (Formula.cardinalLessOrEqual kpair_convention_l .newest ω.weaken))))

derive_free_closed mb_hartogs_m

private theorem mb_hartogs_sat_l (KP₀ : M.Models KP) {n} (ρ : Env M n) (κ ω : Term n) :
    Formula.satisfies ρ (mb_hartogs_m κ ω) ↔
      M.IsHartogsNumber (kp_pair_l KP₀) (κ.eval ρ) (ω.eval ρ) := by
  simp only [mb_hartogs_m,Structure.IsHartogsNumber,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l KP₀) KP₀.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

/-- 源片段包含全部有关的实际单射图，因此精确计算 ω 的 Hartogs 数。 -/
private theorem mb_h_hartogs_l {ω θ K κ : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (hk : M.IsHartogsNumber I κ ω) (wk : M.mem ω K) (kk : M.mem κ K) :
    let L := rt_model_l K ⟨⟨ω,wk⟩⟩
    Formula.satisfies (⟨Fin.cases ⟨κ,kk⟩ (fun _ => ⟨ω,wk⟩),fun _ => ⟨ω,wk⟩⟩ : Env L 2)
      (mb_hartogs_m (.bound 0) (.bound 1)) := by
  let nK : Nonempty {x // M.mem x K} := ⟨⟨ω,wk⟩⟩
  let L := rt_model_l K nK
  let w : L.Domain := ⟨ω,wk⟩
  let k : L.Domain := ⟨κ,kk⟩
  let ρ : Env L 2 := ⟨Fin.cases k (fun _ => w),fun _ => w⟩
  let tr := ZF.h_transitive_l I Z hK
  let kP := ZF.modelsKP Z
  change Formula.satisfies ρ (mb_hartogs_m (.bound 0) (.bound 1))
  simp only [mb_hartogs_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,
    Formula.cardinalLessOrEqual,Formula.satisfies_exists_iff,rt_injection_formula_l tr nK Z.1 (KP.exists_pair kP),
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  refine ⟨rt_ordinal_l tr nK k hk.1,fun a oa => ?_⟩
  change M.mem a.val κ ↔ ∃ f : L.Domain, M.IsSetInjectionFromTo I f.val a.val ω
  have h := hk.2 a.val ((rt_ordinal_iff_l tr nK kP a).mp oa)
  refine h.trans ⟨?_,fun ⟨f,hf⟩ => ⟨f.val,hf⟩⟩
  rintro ⟨f,hf⟩
  obtain_dep ⟨T,pair⟩ := ZF.exists_cartesianProduct Z I a.val ω
  have tK := ZF.h_product_limit_l Z hw lim wθ hK a.property wk pair
  have fK := ZF.h_subsets_l I Z lim hK tK f
    (fun p hp => (pair p).mpr ((fn0_of_function_l kP hf.1).1 p hp))
  exact ⟨⟨f,fK⟩,hf⟩

/-- 两个实际坍塌分别沿逆图读取自身的第一不可数序数。 -/
theorem mb_collapse_hartogs_l {ω ω' θ K c R N d S j κ κ' : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (hk : M.IsHartogsNumber I κ ω)
    (dst : Smem_d I c K R) (src : Smem_d I d N S)
    (map : Smap_d I ω d c N K j) (ww : Rd_entry_d ω' ω j) (kk : Rd_entry_d κ' κ j)
    (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP) :
    let L := smdl_structure_l I (R := S) src.1.2.1
    L.IsOmega ⟨ω',map.1.1.input_mem_of_pairMember ww⟩ ∧
    L.IsHartogsNumber (kp_pair_l kp) ⟨κ',map.1.1.input_mem_of_pairMember kk⟩
      ⟨ω',map.1.1.input_mem_of_pairMember ww⟩ := by
  let wk := map.1.1.output_mem_of_pairMember ww
  let nk : Nonempty {x // M.mem x K} := ⟨⟨ω,wk⟩⟩
  let L := smdl_structure_l I (R := S) src.1.2.1
  let η : Env L 2 := ⟨Fin.cases ⟨κ',map.1.1.input_mem_of_pairMember kk⟩
    (fun _ => ⟨ω',map.1.1.input_mem_of_pairMember ww⟩),fun _ => ⟨ω',map.1.1.input_mem_of_pairMember ww⟩⟩
  let ρ : Env (rt_model_l K nk) 2 := ⟨Fin.cases ⟨κ,map.1.1.output_mem_of_pairMember kk⟩
    (fun _ => ⟨ω,wk⟩),fun _ => ⟨ω,wk⟩⟩
  let φ := mb_hartogs_m (.bound (0 : Fin 2)) (.bound 1)
  have graph : ∀ i, Rd_entry_d (η.bound i).val (ρ.bound i).val j :=
    Fin.cases kk (Fin.cases ww (fun i => Fin.elim0 i))
  have trueK : Formula.satisfies ρ φ := mb_h_hartogs_l CM hw lim wθ hK hk wk _
  have trueN := (smap_source_l I Z hw src.1 dst.1 map φ (mb_hartogs_m_freeClosed _ _ rfl rfl)
    η ⟨ρ.bound,ρ.free⟩ graph).mpr ((smem_formula_l I dst nk φ ρ).mp trueK)
  have wK : (rt_model_l K nk).IsOmega ⟨ω,wk⟩ :=
    rt_omega_l (ZF.h_transitive_l I Z hK) nk Z.1 ⟨ω,wk⟩ hw
  have sw := (Formula.satisfies_isOmega_iff ρ (.bound 1)).mpr wK
  have wc := Formula.isOmega_freeClosed (.bound (1 : Fin 2)) rfl
  have sn := (smap_source_l I Z hw src.1 dst.1 map _ wc η ⟨ρ.bound,ρ.free⟩ graph).mpr
    ((smem_formula_l I dst nk _ ρ).mp sw)
  exact ⟨(Formula.satisfies_isOmega_iff η (.bound 1)).mp sn,
    (mb_hartogs_sat_l kp η (.bound 0) (.bound 1)).mp trueN⟩

/-- 原小片段的 κ 长函数闭性经大坍塌限制到实际大模型中的代表图。
    使用同一条初等图搬运函数、定义域和小模型对象。 -/
theorem mh_collapse_functions_l {ω χ cf C K c R N d S j κ κ' D : M.Domain}
    (hw : M.IsOmega ω) (hc : M.IsCofinality I cf χ) (wχ : M.mem ω χ)
    (kχ : M.mem κ χ) (kc : M.mem κ cf) (hC : H_d I χ C)
    (dst : Smem_d I c K R) (trK : M.TransitiveSet K)
    (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (kk : Rd_entry_d κ' κ j) (cd : Rd_entry_d D C j) :
    ∀ f, M.mem f N → M.IsSetFunctionFromTo I f κ' D → M.mem f D := by
  intro f fN fn
  obtain_dep ⟨g,_,fg⟩ := map.1.1.2.2 f fN
  have gf := (map.function_l Z hw trN trK src dst kk cd fg).mp (fn0_of_function_l (ZF.modelsKP Z) fn)
  obtain_dep ⟨_,cof⟩ := hc.hasCofinalSequence
  have kC := ZF.h_ordinal_l I Z cof.1 hC kχ
  obtain_dep ⟨i,ii⟩ := ZF.exists_identityBijection Z I κ
  have gC := mh_cofinal_function_l CM hw hc wχ kχ kc hC kC ⟨i,ii.1⟩
    (fn0_function_l (ZF.modelsKP Z) gf)
  exact (map.member_l I Z hw src dst fg cd).mpr gC

end YesMetaZFC.SetTheory.Pmax
