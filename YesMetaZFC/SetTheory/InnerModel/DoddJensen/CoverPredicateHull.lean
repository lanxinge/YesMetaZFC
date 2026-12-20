import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateSupport
import YesMetaZFC.SetTheory.KP.OrdinalLimit

/-! # 固定有界关系下的首个遗漏层

只要求谓词本身在壳中固定。把原图限制到低层，已有的有界公式保持性
就能搬运全部低表。首个遗漏层可以在任何高度，无须它受 δ 限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ η i R L N B j a X Y b x : M.Domain}
  {Φ : List Lr_formula}

structure Dj_predicate_gap_d (i R κ η j L N a X Y : M.Domain) : Prop where
  support : M.mem i κ
  fixed : Rd_entry_d R R j
  source : Ja_value_d R η L
  move : Rd_entry_d L N j
  height : Ra_height_d η L
  gap : Ra_first_gap_d R η L a X Y

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Dj_predicate_gap_d.restrict_l (hw : M.IsOmega ω)
    (m : Lr_map_d k ω B j Φ) (g : Dj_predicate_gap_d i R κ η j L N a X Y) :
    ∃ r, M.IsRestrictionOf I r j L ∧ Dj_gap_map_d k ω R η L a X Y N r := by
  obtainₛ r,res := ⟪j ↾ L⟫ using I
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := m.graph
  have fn := res.isSetFunctionFromTo map.1.1 (m.trans L (m.src_l g.move))
  have part {x y} (h : Rd_entry_d x y r) := (res.2 x y).mp h
  have into := (fn0_of_function_l k fn).retarget_l (C := N) fun _ _ xy =>
    (m.mem_l Z hw (part xy).2 g.move).mp (part xy).1
  exact ⟨r,res,g.gap,hw,g.source,g.height,
    ⟨fn0_function_l k into,fun _ _ _ xz yz => m.inj_l (part xz).2 (part yz).2⟩,
    fun {_ φ} d c ρ σ h => m.delta_l Z hw φ c d ρ σ fun i => (part (h i)).2⟩

/-- 在任一高度发现新的低编码，都可取其首次出现处。 -/
theoremₛ Ja_member_d.bounded_gap_l (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (le : Ja_value_d R η L)
    (be : M.mem b η) (low : Ra_bounded_d b x) (mem : Ja_member_d R x) (out : ¬ M.mem x L) :
    ∃ a X Y, Ra_first_gap_d R η L a X Y := by
  obtain_dep ⟨α,T,oa,lt,xt⟩ := mem
  obtain_dep ⟨β,lim,ab⟩ := kp_ordinal_limit_above_l k (ZF.separates_l Z) hw oa
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K R β
  have xu := ja_value_mono_l K (lim.1.transitive α ab) lt lu x xt
  obtain_dep ⟨a,X,Y,_,gap⟩ := ra_first_gap_l Z oe lim le lu be xu low out
  exact ⟨a,X,Y,gap⟩

end

end YesMetaZFC.SetTheory.InnerModel
