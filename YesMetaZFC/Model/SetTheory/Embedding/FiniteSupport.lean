import YesMetaZFC.Model.SetTheory.Embedding.FiniteRestriction
import YesMetaZFC.SetTheory.HereditarySequences
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 所有内部有限程序的共同小传递容器 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 每个程序是自然数上实际有限赋值的一行，完整查询码表遗传可数。 -/
theoremₛ scode_h_l {ω χ K P L C}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) : M.mem P K ∧ M.mem L K ∧ M.mem C K := by
  have tr := ZF.h_transitive_l I Z layer
  have wK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer wχ
  have pK := ZFC.h_product_l CM hw reg wχ layer wK wK prod
  have lK := ZFC.h_product_l CM hw reg wχ layer wK pK ops
  obtain_dep ⟨J,jK,space⟩ := ZFC.h_fseq_l CM hw reg wχ layer lK
  refine ⟨pK,lK,ZFC.h_small_closed_l I CM hw reg wχ layer ?_ wχ (scode_countable_l I Z hw codes)⟩
  intro a aC
  obtain_dep ⟨n,F,k,pair,program,kn⟩ := (codes a).mp aC
  have nw := program.1
  have kω := hw.transitive kp n nw k kn
  have seq : M.IsSetFunctionFromTo I F n L := ⟨program.2.1.2.1,program.2.1.2.2,fun r rn => by
    obtain_dep ⟨c,rc⟩ := (program.2.1.2.2 r).mp rn
    exact ⟨c,sfm_node_mem_l I Z hw prod ops (hw.transitive kp n nw r rn) (program.2.2 r c rc),rc⟩⟩
  balance [ZFC.h_kpair_l, (tr J jK F ((space F).mpr ⟨n,nw,seq⟩)), (tr ω wK k kω)]

/-- 一个大小不超过 μ 的传递集容纳程序码、字母表和自然数。 -/
theoremₛ scode_container_l {ω μ θ} (hw)
    (inf : M.IsInfiniteCardinal I ω μ) (next : M.IsHartogsNumber I θ μ) :
    ∃ P L C A, M.IsCartesianProduct I P ω ω ∧ M.IsCartesianProduct I L ω P ∧ Scode_d I ω C ∧
      M.TransitiveSet A ∧ M.CardinalLessOrEqual I A μ ∧ M.mem ω A ∧ M.mem L A ∧ M.mem C A := by
  obtainₛ P, prod := ⟪ω ×ₖ ω⟫
  obtainₛ L, ops := ⟪ω ×ₖ P⟫
  obtain_dep ⟨C, codes⟩ := scode_exists_l I Z hw
  have reg := ZFC.hartogs_regular_l I CM hw inf next
  have wt := (next.2 ω (hw.isOrdinal kp)).mpr inf.2
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain ⟨_, lh, ch⟩ := scode_h_l CM hw reg wt hh prod ops codes
  obtain_dep ⟨Q, lc⟩ := I.total L C
  obtain_dep ⟨R, wr⟩ := I.total ω Q
  have qh := ZFC.h_kpair_l CM hw reg wt hh lc lh ch
  have rh := ZFC.h_kpair_l CM hw reg wt hh wr (ZF.h_ordinal_l I Z reg.isLimitOrdinal hh wt) qh
  obtain_dep ⟨A, i, tc, it, _, f⟩ := (hh R).mp rh
  obtain_dep ⟨_, g⟩ := (next.2 i (next.1.mem it)).mp it
  have pair {p x y} (tag : KPair_d M p x y) (pa : M.mem p A) : M.mem x A ∧ M.mem y A := by
    have under z (e : z = x ∨ z = y) : M.mem z A := by
      obtain_dep ⟨u, up, zu⟩ := (kpair_union_l M tag z).mpr e
      exact tc.1 u (tc.1 p pa u up) z zu
    exact ⟨under x (.inl rfl), under y (.inr rfl)⟩
  obtain ⟨wa, qa⟩ := pair wr tc.2.1
  exact ⟨P, L, C, A, prod, ops, codes, tc.1, ZF.exists_compositionInjection Z I f g, wa, pair lc qa⟩

end YesMetaZFC.SetTheory.Internal
