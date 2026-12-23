import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterErase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterInverse

/-! # 添加低序数参数保持单值生成
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S d P i x y r A z h q p u v α B Q U : M.Domain}
variable {W K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R)
include Z hw oa lx hs
variable {g : Ru_kind M}
    (lim : M.IsLimitOrdinal r) (rx : M.MemberSubset r X)
include lim rx

/-- 把额外的低坐标 W 与原支持合并。新项先删去 W 取回原参数，
再以原支持运行原公式。 -/
theoremₛ Rp_term_d.enlarge_l (qx : M.mem q X) (erase : Rp_erase_d q p W)
    (fin : Finite_d I ω W) (small : M.MemberSubset W r)
    (term : Rp_term_d ω r hs g p y) : Rp_term_d ω r hs g q y := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have nat := ja_nat_subset_l Z hw lx qx
  have wx := rd_finite_mem_l Z hw cl qx fin fun _ h => rx _ (small _ h)
  haveₛ⟨P,px,fp,pr,Φ,test,first⟩ := term
  haveₛ⟨U,S,ux,sx,fs,sr,pack⟩ := ja_np_exists_l Z hw oa lx lim nat rx wx px fin fp small pr
  let Ψ := fun z S v => ∃ U, M.mem U X ∧ ∃ W, M.mem W X ∧ ∃ P, M.mem P X ∧
    ∃ u, M.mem u X ∧ (Ra_np_d U W P S ∧ Rp_trim_d g.uses_table v u W) ∧ Φ z P u
  have check : Rp_form_d hs (l := 7) (fun v => Ra_np_d (v 3) (v 2) (v 1) (v 5) ∧
      Rp_trim_d g.uses_table (v 6) (v 0) (v 2)) :=
    rp_delta_l Z hs tr
      (set! (u P W U _ S v) ⟪⌜ra_np_m⌝ₚ(U,W,P,S) ∧ ⌜rp_trim_m g.uses_table⌝ₚ(v,u,W)⟫)
      (.conj (ra_np_delta_l ..) (rp_trim_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (ra_np_sat_l k ..) (rp_trim_sat_l Z.1 ..)))
  have rules := rp_closed_l hs
  have both := rules.conj check (rules.rename test (fun i => ([4,1,0] : List (Fin 7)).get i))
  refine ⟨S,sx,fs,sr,Ψ,rules.ex (rules.ex (rules.ex (rules.ex both))),fun z zx => Iff.trans ?_ (first _ zx)⟩
  constructor
  · rintro ⟨v,vx,d,_,_,_,_,_,_,u,uX,⟨key,step⟩,hit⟩
    obtain ⟨rfl,rfl⟩ := pack.unique_l Z hw key
    exact ⟨u,uX,(erase.default_l k tr cl qx uX).mpr ⟨v,vx,d,step⟩,hit⟩
  rintro ⟨u,uX,d,hit⟩
  haveₛ⟨v,vx,def',step⟩ := (erase.default_l k tr cl qx uX).mp d
  exact ⟨v,vx,def',U,ux,W,wx,P,px,u,uX,⟨pack,step⟩,hit⟩

/-- 若 Q 在 r 以上的部分 P 已能单值生成全层，完整 Q 也能。 -/
theoremₛ Rp_gen_d.include_low_l (fin : Finite_d I ω Q) (high : Rmp_high_d r Q P)
    (tag : KPair_d M p P h) (key : KPair_d M q Q h) (qx : M.mem q X)
    (gen : Rp_gen_d ω r hs g p) : Rp_gen_d ω r hs g q := by
  obtainₛ W,cut := ⟪x ∈ Q | x ∈ r⟫
  have part := ZF.finite_subset_l I Z fin (show M.MemberSubset W Q from fun _ h => ((cut _).mp h).1)
  have diff : Rmp_high_d W Q P := by
    intro i
    rw [high,cut]
    exact and_congr_right fun iq => not_congr (and_iff_right iq).symm
  have erase := rp_erase_l.mpr ⟨Q,P,h,key,tag,diff⟩
  exact fun _ h => (gen _ h).enlarge_l Z hw oa lx hs lim rx qx erase part (fun _ v => ((cut _).mp v).2)

end YesMetaZFC.SetTheory.InnerModel
