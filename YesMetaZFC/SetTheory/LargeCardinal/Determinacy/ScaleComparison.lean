import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ScaleTrees
import YesMetaZFC.SetTheory.Descriptive.Scale.Convergence
open scoped YesMetaZFC.Tactic.Slim

/-! # 同一查询收益及其补集的两张半尺度表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Ms_sign_d.comparisons_l {ω β P U L e θ C J Y F B X Q D T W} {b}
    (base : Baire_d I ω B) (scheme : Ms_scheme_d Z ω β P U L e θ C J Y F)
    (sign : Ms_sign_d Z b ω B X P U e θ J Y F Q D T W) :
    ∃ K, M.IsSetRelation I K ∧ Sm_table_d ω θ Y F W B K ∧ Ss_scale_d I b ω B X K := by
  letₛ V := ⟪ω × B⟫ using I
  obtain ⟨K,rel,table⟩ := sm_table_l Z hV θ Y F W
  exact ⟨K,rel,table,table.scale_l Z base scheme.strong.1.1 scheme.pair scheme.words
    (ZFC.dc_l I CM base.1) sign.projection⟩

theoremₛ Tc_low_d.scales_l {ω η m B X i j δ β} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω m) (meas : Measurable_d I m) (base : Baire_d I ω B)
    (low : Tc_low_d I ω η m B X) (row : Rd_entry_d i δ η) (prior : Rd_entry_d j β η) (ji : M.mem j i) :
    ∃ P U L e θ C J Y F Q D T S W W' K K', M.mem θ m ∧ Ms_scheme_d Z ω β P U L e θ C J Y F ∧
      Ms_sign_d Z true ω B X P U e θ J Y F Q D S W ∧
      Ms_sign_d Z false ω B X P U e θ J Y F Q D T W' ∧
      M.IsSetRelation I K ∧ Sm_table_d ω θ Y F W B K ∧ Ss_scale_d I true ω B X K ∧
      M.IsSetRelation I K' ∧ Sm_table_d ω θ Y F W' B K' ∧ Ss_scale_d I false ω B X K' := by
  obtain ⟨w,_,hw,wb,_,strong,_⟩ := seq.woodin j β prior
  obtain rfl := hw.eq_l Z.1 base.1
  obtain ⟨P,U,L,e,θ,C,J,Y,F,Q,D,T,S,W,W',tm,scheme,pos,neg⟩ :=
    low.scale_trees_l CM seq bound meas base row wb (seq.increasing _ _ _ _ ji prior row) strong
  obtain ⟨K,rk,hk,sp⟩ := pos.comparisons_l CM base scheme
  obtain ⟨K',rk',hk',sn⟩ := neg.comparisons_l CM base scheme
  exact ⟨P,U,L,e,θ,C,J,Y,F,Q,D,T,S,W,W',K,K',tm,scheme,pos,neg,rk,hk,sp,rk',hk',sn⟩

end YesMetaZFC.SetTheory.LargeCardinal
