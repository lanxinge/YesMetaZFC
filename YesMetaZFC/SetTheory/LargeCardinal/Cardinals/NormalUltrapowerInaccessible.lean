import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonInaccessible
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerAbsolute
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

/-! # 正规测度集中在不可达基数上 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 恒等种子与地面 κ 共用累积层的完整幂集。正则性与强极限性只在这两层中比较，
    再由原正规测度的 Łoś 反射得到严格无界的不可达点集。 -/
theorem nm_inaccessible_reflect_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (strong : M.IsStrongLimitCardinal I κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U) :
    ∃ C, M.mem C U ∧
      (∀ α, M.mem α C ↔ M.mem α κ ∧ M.mem ω α ∧ M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  let N := nu_structure_l I hU.1 Z
  let NZ := ZFC.models_zf_l (nu_models_zfc_l CM hU)
  have hk := reg.isCardinal.1
  have lim := reg.isLimitOrdinal
  obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I Z hk
  obtain_dep ⟨P,B,Q,pow,copy,_,target,_,_,_⟩ :=
    nu_rank_power_l CM hU hw above hk hn complete normal rV
  obtain_dep ⟨s,id⟩ := nu_identity_exists_l Z κ
  obtain_dep ⟨w,iw⟩ := nu_image_total_l I hU.1 Z ω
  let k := nu_class_l I hU.1 s
  have ck : Nu_copy_d CM hU κ k := nu_identity_seed_l Z hk hU hn complete normal id
  have wV := ZF.v_ordinal_mem_l I Z rV above
  have cw : Nu_copy_d CM hU ω w := nu_rank_pred_l Z CM hw above hk hU hn complete rV wV iw
  have sw := v_transitive_l I rV ω wV
  have sk := ZF.v_ordinal_subset_l I Z rV
  have wP := (pow ω).mpr sw
  have kP := (pow κ).mpr sk
  have wQ := (target w).mpr ((cw.subset_l CM hU copy).mpr sw)
  have kQ := (target k).mpr ((ck.subset_l CM hU copy).mpr sk)
  let np : Nonempty {x // M.mem x P} := ⟨⟨κ,kP⟩⟩
  let nq : Nonempty {x // N.mem x Q} := ⟨⟨k,kQ⟩⟩
  let ρ : Env (rt_model_l P np) 2 := ⟨Fin.cases ⟨κ,kP⟩ (fun _ => ⟨ω,wP⟩),fun _ => ⟨κ,kP⟩⟩
  let η : Env (rt_model_l Q nq) 2 := ⟨Fin.cases ⟨k,kQ⟩ (fun _ => ⟨w,wQ⟩),fun _ => ⟨k,kQ⟩⟩
  let φ := sc_inaccessible_m (.bound (1 : Fin 2)) (.bound 0)
  have closed : φ.FreeClosed := sc_inaccessible_m_freeClosed _ _ rfl rfl
  have old := (fj_inaccessible_absolute_l Z lim rV pow np ρ (.bound 1) (.bound 0) rfl).mpr
    ⟨above,reg,strong⟩
  have moved := (nu_power_truth_l CM hU hw above hk hn complete normal rV pow copy target φ closed ρ η
    (Fin.cases ck (fun _ => cw))).mp old
  have rk := nu_rank_identify_l CM hU hw above hk hn complete normal rV id copy
  have lk := nu_identity_limit_l CM hU lim hn complete normal id
  have new := (fj_inaccessible_absolute_l NZ lk rk target nq η (.bound 1) (.bound 0) rfl).mp moved
  let a : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let b : Env N 1 := ⟨fun _ => w,fun _ => w⟩
  have read {T : Structure.{u}} (ZT : T.Models ZF) (ξ : Env T 2) :
      Formula.satisfies ξ φ ↔ T.mem (ξ.bound 1) (ξ.bound 0) ∧
        T.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZT)) (ξ.bound 0) ∧
        T.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZT)) (ξ.bound 0) := by
    simp only [φ,sc_inaccessible_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_isRegularCardinal_iff (kp_pair_l (ZF.modelsKP ZT)) ZT.1,
      Formula.satisfies_isStrongLimitCardinal_iff (kp_pair_l (ZF.modelsKP ZT)) ZT.1]
    rfl
  obtain_dep ⟨C,sep,refl⟩ := nu_reflect_l CM hU φ closed a b (fun _ => iw) id
  have large := refl.mp ((read NZ (b.push k)).mpr new)
  exact ⟨C,large,fun α => (sep α).trans (and_congr_right fun _ => read Z (a.push α)),
    nm_large_unbounded_l Z hk hU hn complete large⟩

/-- 由原可测性选取严格无界的不可达基数，供小泛型的比较高度使用。 -/
theorem measurable_inaccessible_reflect_l {ω κ : M.Domain}
    (hw : M.IsOmega ω) (meas : Measurable_d I κ) :
    ∃ C, (∀ α, M.mem α C ↔ M.mem α κ ∧ M.mem ω α ∧ M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α) ∧
      ∀ β, M.mem β κ → ∃ α, M.mem α C ∧ M.mem β α := by
  have reg := meas.regular_l I Z
  have strong := meas.strong_limit_l I CM
  obtain_dep ⟨U,hU,hn,complete,normal⟩ := measurable_normal_l I (ZFC.models_zfdc_l CM) meas
  obtain_dep ⟨_,w,_,hw',above,_,_,_⟩ := meas
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  obtain_dep ⟨C,_,points,up⟩ := nm_inaccessible_reflect_l CM hw (eq ▸ above) reg strong hU hn complete normal
  exact ⟨C,points,up⟩

end YesMetaZFC.SetTheory.LargeCardinal
