import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerParameters
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TargetLayer

/-! # 高次商的低级理论行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f f' g P i a b A n h H D F q p : M.Domain}
variable {β m E B J L Q U G a' ρ σ ν θ h' p' K l : M.Domain}

/-- 给出目标高度和每一级的实际目标行，保留已有整表、投射、指定参数处的缺失、坚实标准参数和本级单值生成性。 -/
def Eu_lower_d (l : M.Models KP) (ω c X b Y θ m d L F J j : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) : Prop :=
  ∃ β, Ra_height_d β Y ∧ ∀ n A ρ, M.MemberSubset n m → Rth_level_d l ω c X θ n A ρ →
    ∃ E ν, Rth_level_d l ω b Y β n E ν ∧ Eu_preserve_d ω d L F J A θ E ∧
      Eu_image_d ω X Y d L F J j ρ ν ∧
      (∃ g tgt, Ru_at_d l ω c X θ n g ∧ Ru_at_d l ω b Y β n tgt ∧
        Rk_prev_d l ω c X θ A g ∧ Rk_prev_d l ω b Y β E tgt ∧
        ∀ p q, Rd_entry_d p q j → Rp_gen_d ω ρ hs g p → Rp_gen_d ω ν sy tgt q) ∧
      ∀ p h p' h', Rd_entry_d p p' j → Rd_entry_d h h' j →
        (M.mem ρ θ → (Rp_data_d A ρ p h ↔ Rp_data_d E ν p' h')) ∧
        (Rp_std_d l ω θ A ρ p h → Rp_solid_d A p h →
          Rp_std_d l ω β E ν p' h' ∧ Rp_solid_d E p' h')

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

theoremₛ Eu_action_d.lower_degrees_l : Eu_lower_d k ω c X b Y θ m d L F J j act.quot.source.model act.quot.target := by
  haveₛ⟨β,ob,ht⟩ := KP.ordinal_part_l k act.quot.collapse.transitive
  refine ⟨β,ht,fun n A ρ nm lev => ?_⟩
  haveₛ⟨E,ν,dst⟩ := rth_level_exists_l Z act.quot.source.omega ob b Y n lev.unfold_l.1
  have keep := act.preserve_l Z ht lev nm dst
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨_,_,og,ly,_,cut⟩ := act.construct_l Z oa lx old
  haveₛ⟨hx,stage⟩ := uq.source.ready
  have left := act.lower_layer_l Z lev nm
  have high : Rth_above_d k ω c X θ ω n := fun i h => stage.previous i (nm i h)
  haveₛ⟨right,high'⟩ := act.target_layer_l Z ht nm dst
  haveₛ⟨g,a,f⟩ := left.prev_l Z hw oa lx uq.source.model uq.source.amenable hx old high
  haveₛ⟨tgt,a',f'⟩ := right.prev_l Z hw og ly uq.target (uq.level_l Z).2 ht cut high'
  exact ⟨E,ν,dst,keep,act.projection_image_l Z ht lev nm dst keep,
    ⟨g,tgt,a,a',f,f',fun _ _ => act.lower_generation_l Z ht lev nm dst a a' f⟩,
    fun p h p' h' pp hh =>
    ⟨fun rt => act.parameter_iff_l Z ht lev nm dst rt pp hh,
      fun std solid => act.lower_standard_l Z ht lev nm dst std solid pp hh⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
