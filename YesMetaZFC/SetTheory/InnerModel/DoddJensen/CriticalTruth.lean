import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalRankMap
import YesMetaZFC.Model.SetTheory.Embedding.FiniteRestriction
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem

/-! # 不可达秩层的内部有限真值表

公式码和字母表可以选在较小的秩层中。任一内部有限赋值都在目标秩层中，
故全赋值域和真值关系本身都只是这一秩层的子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω i ν A X R c : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dj_truth_l (hw : M.IsOmega ω) (li : M.IsLimitOrdinal i) (wi : M.mem ω i)
    (iv : M.mem i ν) (lv : M.IsLimitOrdinal ν) (ra : V_d I i A) (rx : V_d I ν X) (R : M.Domain) :
    ∃ P L C J T, M.IsCartesianProduct I P ω ω ∧ M.IsCartesianProduct I L ω P ∧ Scode_d I ω C ∧
      M.mem L A ∧ M.mem C A ∧ M.MemberSubset J X ∧ M.MemberSubset T X ∧ Sft_truth_d k ω X R L C J T := by
  have wa := ZF.v_ordinal_mem_l I Z ra wi
  have ax := (v_transitive_l I rx) A (ZF.v_mem_l I Z ra rx iv)
  obtainₛ P, prod := ⟪ω ×ₖ ω⟫
  obtainₛ L, ops := ⟪ω ×ₖ P⟫
  have la := ZF.v_product_mem_l I Z ra li wa (ZF.v_product_mem_l I Z ra li wa wa prod) ops
  obtain_dep ⟨C, code⟩ := scode_exists_l I Z hw
  have ca := scode_rank_mem_l Z hw li ra wa code
  obtain_dep ⟨J, space⟩ := ZF.fseq_space_exists_l I Z hw X
  have sub : M.MemberSubset J X := by
    intro s sj
    obtain_dep ⟨n, nw, fn⟩ := (space s).mp sj
    exact (ZF.v_finite_function_l Z hw lv rx (ax ω wa) nw fn).elim fun _ h => h.2.2
  obtain_dep ⟨T, bound, table⟩ := sft_table_l Z ω X R C J
  refine ⟨P, L, C, J, T, prod, ops, code, la, ca, sub, ?_, (sft_fseq_iff_l Z hw).mpr space,
    bound, fun _ _ _ _ _ _ _ _ _ _ prog => sft_chart_l Z hw prog code space table⟩
  intro p pt
  obtain_dep ⟨a, ac, f, fj, pair⟩ := bound p pt
  exact ZF.v_kpair_mem_l Z lv rx (ax a (v_transitive_l I ra C ca a ac)) (sub f fj) pair

theoremₛ dj_membership_l (m : Smem_d I c X R) : Rd_fun_d .mem X X X R := by
  intro p
  constructor
  · intro pr
    obtain_dep ⟨x, y, tag⟩ := m.1.2.2.1 p pr
    obtain ⟨xx, yx, xy⟩ := (m.2 x y).mp ⟨p, tag, pr⟩
    exact ⟨x, y, xx, yx, xy, tag⟩
  · rintro ⟨x, y, xx, yx, xy, tag⟩
    obtain_dep ⟨q, qp, qr⟩ := (m.2 x y).mpr ⟨xx, yx, xy⟩
    exact I.unique qp tag ▸ qr

local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ dj_core_truth_l {r A v X} (li : M.IsLimitOrdinal r.val)
    (wi : M.mem ω r.val) (iv : M.mem r.val v.val) (lv : M.IsLimitOrdinal v.val)
    (ra : V_d J r A) (rx : V_d J v X) (m : Smem_d I c X.val R) :
    ∃ P L C F T, M.IsCartesianProduct I P ω ω ∧ M.IsCartesianProduct I L ω P ∧ Scode_d I ω C ∧
      M.mem L A.val ∧ M.mem C A.val ∧ Dj_core_d k ω F ∧ Dj_core_d k ω T ∧
      M.MemberSubset F X.val ∧ M.MemberSubset T X.val ∧ Sft_truth_d k ω X.val R L C F T := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have ori : D.mem o r := Eq.mpr (congrArg (fun z => M.mem z r.val) eq) wi
  have lim := (KP.kp_limit_image_l l k e im.inj im.full (a := v)).mpr lv
  have ov := lim.1.transitive r iv o ori
  obtain_dep ⟨d, B, code⟩ := smdl_membership_l J W ⟨o, ZF.v_ordinal_mem_l J W rx ov⟩
  have mb : Smem_d J d X B := code
  obtain ⟨_, rfl⟩ := smem_unique_l I Z.1 (image_smem_l e im.inj im.full l k mb) m
  obtain_dep ⟨P, L, C, F, T, prod, ops, codes, la, ca, fx, tx, chart⟩ :=
    dj_truth_l W ho ((KP.kp_limit_image_l l k e im.inj im.full (a := r)).mpr li) ori iv lim ra rx B
  let ρ : Env D 7 := ⟨fun i => [o,X,B,L,C,F,T].get i, fun _ => o⟩
  let φ := sft_truth_m (.newest : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have abs := delta0_image_l e im.inj im.full (φ := φ) (sft_truth_delta_l ..) ρ
  have out : Sft_truth_d k o.val X.val B.val L.val C.val F.val T.val :=
    (sft_truth_sat_l k _ _ _ _ _ _ _ _).mp (abs.mp ((sft_truth_sat_l l ρ _ _ _ _ _ _ _).mpr chart))
  have pair {a b p : D.Domain} := Model.Forcing.Internal.image_product_l (hEM := l.1)
    (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
    e im.inj im.full (X := a) (Y := b) (P := p)
  exact ⟨P.val, L.val, C.val, F.val, T.val, Eq.mp (congrArg (fun w => M.IsCartesianProduct I P.val w w) eq) (pair prod),
    Eq.mp (congrArg (fun w => M.IsCartesianProduct I L.val w P.val) eq) (pair ops),
    Eq.mp (congrArg (fun w => Scode_d I w C.val) eq) (image_scode_l e im.inj im.full W Z ho wo codes),
    la, ca, F.property, T.property, KP.kp_sub_image_l e im.full fx, KP.kp_sub_image_l e im.full tx,
    Eq.mp (congrArg (fun w => Sft_truth_d k w X.val B.val L.val C.val F.val T.val) eq) out⟩

end YesMetaZFC.SetTheory.InnerModel
