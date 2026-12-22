import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalTruth

/-! # 把自复制图限制为内部初等映射

赋值空间与真值关系都随图搬运。源、靶两侧只需各自通过有限表的核验，
不必先证明图逐点固定真值表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω ν B U g P L C X R c J T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Dj_base_d
variable (s : Dj_base_d k ν B U ν B U g) (xx : Rd_entry_d X X g)
include s xx

private theoremₛ relation_l (m : Smem_d I c X R) : Rd_entry_d R R g := by
  have xb := (s.inject_l Z).1.input_mem_of_pairMember xx
  have val := dj_membership_l Z m
  have rb := s.closed_l Z .mem X X X xb xb xb R val
  chaseₛ [(s.inject_l Z)] at R as ⟨S, _, rs⟩
  obtain_dep ⟨_, _, _, _, src, dst, f⟩ := s.graph
  have out := (f.rud_l I k src dst s.trans s.trans .mem xx xx xx rs).mp val
  exact rd_fun_unique_l Z.1 out val ▸ rs

/-- 复制图在固定秩层上的限制，保持模型内部的所有公式。 -/
theoremₛ internal_l {A} (hw : M.IsOmega ω) (tr : M.TransitiveSet A) (wa : M.mem ω A)
    (fix : ∀ x, M.mem x A → Rd_entry_d x x g) (m)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (la : M.mem L A) (ca : M.mem C A)
    (jb : M.mem J B) (tb : M.mem T B) (h : Sft_truth_d k ω X R L C J T) :
    ∃ f, M.IsRestrictionOf I f g X ∧ Smap_d I ω c c X X f := by
  have inj := s.inject_l Z
  chaseₛ as xb : M.mem X B
  chaseₛ [inj] at J as ⟨J', _, jj⟩
  chaseₛ [inj] at T as ⟨T', _, tt⟩
  exact sft_restriction_l Z (fun {_} {_} dp cp => s.delta_l Z dp cp) hw inj s.trans tr wa fix
    m.1 m.1 prod ops codes la ca xx (s.relation_l Z xx m) jj tt h

end Dj_base_d

end YesMetaZFC.SetTheory.InnerModel
