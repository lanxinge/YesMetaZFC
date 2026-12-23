import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ImageGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectedNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Supremum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeDiagonal

/-! # 作用次数投射与逐点像上确界的等式
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ f P a b r A V n z h H D F u : M.Domain}
variable {v α β m E B J L Q T U G ξ A' ρ σ τ ν θ K O C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 当源由末行投射层上的低码单值生成时，目标投射准确等于逐点像上确界。
若它更大，给上确界处的目标初段编号。该段既含低码的像，又含全部支撑，
因而能在本次作用的语言中单值生成整个商，和此界处的完整理论矛盾。 -/
theoremₛ Eu_action_d.top_image_l (succ : M.SuccessorOf n m)
    (top : Ru_top_d k ω c X θ d n A ρ (.step θ m D σ))
    (ht : Ra_height_d β Y) (right : Rth_level_d k ω b Y β n A' τ)
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d C α X)
    (old : Rs_def_d act.quot.source.model (n := 2) (fun v => Ra_cut_d C (v 0) (v 1)))
    (lg : M.IsLimitOrdinal γ) (lt : InnerModel.Ja_value_d C γ T) (height : Ra_height_d ρ T)
    (tx : M.MemberSubset T X) (span : Ru_span_d act.quot.source.model (.step θ m D σ) T) :
    Ra_image_union_d j ρ τ := by
  have uq := act.quot
  have hw := uq.source.omega
  have keep := act.high_preserve_l Z succ top ht right named
  haveₛ⟨ν,lim,img,step⟩ := act.sup_l Z top
  have lower := act.sup_le_l Z top ht right keep img
  haveₛ⟨O,a,ob,ly,fin,_⟩ := act.construct_l Z oa lx old
  haveₛ⟨z,zy⟩ := uq.target.1.2.1
  have oh := (ht.nonempty_limit_l Z ob ly zy).1
  have proj := right.unfold_l.2.1
  rcases KP.ordinal_trichotomy_l k lim.1 (proj.ordinal_l oh) with eq | small | large
  · exact eq ▸ img
  case inr.inr => exact (KP.mem_irrefl_d k τ (lower _ large)).elim
  have ny := ((ht _).mp (proj.sub_l oh _ small)).1
  haveₛ⟨r,V,ra,vy,lv,hv⟩ := ja_en_prefix_layer_l Z hw ob ly lim ny
  haveₛ⟨f,fy,inj⟩ := ja_level_number_l Z hw (ob.mem ra) lv lim hv ob ly vy
  have tr := ja_value_trans_l K lx
  have carry u z (ut : M.mem u T) (uz : Rd_entry_d u z j) : M.mem z V :=
    (act.bounded_l Z).prefix_l Z hw fin tr (ja_value_closed_l K oa lx)
      lg lt height tx (ob.mem ra) lv hv lim.1 step ut uz
  have low : M.MemberSubset ν V := fun _ h => ((hv _).mp h).1
  have wv : M.MemberSubset ω V := fun _ h => low _ (hw.subset_limitOrdinal k lim _ h)
  haveₛ⟨_,crit,ld⟩ := act.critical
  have dn := step _ _ top.low crit.image
  have support : M.MemberSubset L V := fun _ h => low _ (lim.1.transitive _ dn _ (ld _ h))
  haveₛ⟨E,ξ,dst,next⟩ := right.prev_l hw succ
  have gen := act.generate_l Z ht dst named tx span (ja_value_closed_l K (ob.mem ra) lv).1
    (uq.collapse.transitive _ vy) wv support carry
  have sub : M.MemberSubset ξ Y := fun _ h => ((ht _).mp (dst.unfold_l.2.1.sub_l oh _ h)).1
  exact (gen.missing_l Z hw ob ly uq.target (uq.level_l Z).2 sub next lim.1
    (uq.collapse.transitive _ ny) vy fy inj (proj.2 _ small)).elim

end YesMetaZFC.SetTheory.LargeCardinal
