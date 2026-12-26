import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelExecution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Values
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftNames

/-! # 正次数移位的低层测试取像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' f g P P' r δ A V n h H D β E : M.Domain}
variable {B T U T' H' ρ τ π θ K l : M.Domain}

/-- 正次数移位的输入数据。低层任意集合上的测试都能在其像上逐点重算。
这里没有指定移动支撑的图，也没有假定任一商良基。 -/
structure Ej_map_d (l : M.Models KP) (ω c X A R d H P e Y B S δ H' P' d' π : M.Domain)
    (g h : Ru_kind M) : Prop where
  src : Eu_base_d l ω c X A R d H P g
  dst : Eu_base_d l ω e Y B S δ H' P' h
  lang : Rj_lang_d l X Y π g h
  bound : Rd_entry_d d d' π
  sub : M.MemberSubset δ d'
  trace : ∀ T T', M.mem T H → Rd_entry_d T T' π → Rj_trace_d src.model dst.model π g h T T'

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
include Z

/-- 每个低层域都在作用层中有真实的 d 编号。 -/
theoremₛ Eu_base_d.number_l (src : Eu_base_d k ω c X A R d H P g) (th : M.mem T H) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f T d := by
  haveₛ⟨_,_,_,lim,lh,ht,dt,size,cut⟩ := src.levels
  haveₛ⟨U,r,_,tr,tu,rh,inj⟩ := ja_container_l Z src.omega lim lh ht dt size th
  haveₛ⟨f,fh,fn⟩ := ja_restrict_injection_l Z lim.1 lh rh th ((ht _).mp dt).1 inj (tr T tu)
  exact ⟨f,ja_value_mono_l K cut.above lh cut.level _ fh,fn⟩

/-- 只从有界图与本行真理论的正向传递建立移位。
两个投射不必在图下对应，两个输入界也允许严格缩小。 -/
theoremₛ ej_map_l (src : Eu_base_d k ω c X A R d H P g) (dst : Eu_base_d k ω e Y B S δ H' P' h)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (lev : Rth_level_d k ω c X θ n D ρ) (out : Rth_level_d k ω e Y β n E τ)
    (dr : M.mem d ρ) (lift : Rth_lift_d π D ρ E τ) : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h := by
  haveₛ⟨U,_,_,lim,_,_,dt,_,cut⟩ := src.levels
  haveₛ⟨V,_,_,_,_,_,_,_,cut'⟩ := dst.levels
  have lx : Ra_level_d U X := ⟨_,cut.ordinal,cut.level⟩
  have ly : Ra_level_d V Y := ⟨_,cut'.ordinal,cut'.level⟩
  have hw := src.omega
  have lang := tag.lang_l Z hw lx ly src.model dst.model src.amenable dst.amenable map tag' src.ready dst.ready
  haveₛ⟨low,left⟩ := tag.row_l Z hw lx src.ready lev
  haveₛ⟨high,right⟩ := tag'.row_l Z hw ly dst.ready out
  refine ⟨src,dst,lang,dd,sub,fun T T' th tt => ?_⟩
  haveₛ⟨f,fx,inj⟩ := src.number_l Z th
  exact lift.trace_l Z lang hw dst.amenable.1 low high left right lev (lim.1.mem dt) dr dd tt fx inj

end YesMetaZFC.SetTheory.LargeCardinal
