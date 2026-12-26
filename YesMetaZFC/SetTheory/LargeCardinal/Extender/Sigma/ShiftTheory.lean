import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTableImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftLow

/-! # 正次数移位的真理论传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' g P P' x y a b δ A V n h H : M.Domain}
variable {D D' F F' α β μ E E' B B' J L s T c' U W G N V' H' U' : M.Domain}
variable {A' ρ σ τ S' π ν θ L' G' α' R' K J' ν' e' j' μ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (src : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j g) (dst : Eu_action_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' j' h)
include Z src dst
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h) (inj : Co_inj0_d L L' s)
    (motion : Ej_motion_d shift L L' s G G' N) (sq : Ew_square_d J N J' τ)
    (elem : Spred_s0map_d I c' R' e' S' τ src.quot.target.1 dst.quot.target.1)
include shift inj motion sq elem
variable (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (top : Ru_top_d k ω c X θ d n E ρ g) (high : Ru_top_d k ω e Y β δ n E' σ h)
    (lift : Rth_lift_d π E ρ E' σ)
    (hu : Ra_height_d α U) (hu' : Ra_height_d α' U')
    (low : Rth_level_d k ω c' U α n D μ) (upper : Rth_level_d k ω e' U' α' n D' μ')
    (names : Ej_low_d k ω src.quot.source.model g) (more : Ej_low_d k ω dst.quot.source.model h)
include tag tag' top high lift hu hu' low upper names more

/-- 不要求目标作用满足投射上界。源查询界只要被一个低常值像界住，
便可把整张表送到目标的真实投射以下。 -/
theoremₛ Ej_motion_d.lift_l (img : Ra_image_union_d j ρ ν) : Rth_lift_d τ D ν D' μ' := by
  have keep := src.shift_keep_l Z tag top hu low names
  have keep' := dst.shift_keep_l Z tag' high hu' upper more
  haveₛ⟨_,_,oa,ly,_⟩ := dst.quot.order
  haveₛ⟨_,yy⟩ := dst.quot.source.model.1.2.1
  have ob := (high.height.nonempty_limit_l Z oa ly yy).1
  haveₛ⟨ν',_,img',_⟩ := dst.sup_l Z high
  have sub := dst.sup_le_l Z high hu' upper keep' img'
  have below := motion.below_l Z shift inj src.quot dst.quot sq tag tag' top ob high.layer.theory lift
    src.diagonal dst.diagonal dst.elementary.inject.1 elem low keep keep' img img'
  intro a b x y T W ab xy tw hit
  haveₛ⟨bv,table⟩ := below _ _ _ _ _ _ ab xy tw hit
  exact ⟨sub b bv,table⟩

end YesMetaZFC.SetTheory.LargeCardinal
