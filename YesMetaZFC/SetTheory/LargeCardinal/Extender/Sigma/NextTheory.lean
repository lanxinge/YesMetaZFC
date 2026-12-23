import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.MissingTheory

/-! # 正次数作用的高一行理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P a b A n h H F q p β E B J L : M.Domain}
variable {Q T U W G ζ a' ρ τ θ p' K l ζ' : M.Domain}

/-- 指定生成参数 h 后，高一行的小理论及移动末界。
小理论的像可以有多余条目；在最早缺表的极限界，还需弱可顺从性。 -/
structure Eu_next_d (l : M.Models KP) (ω c X b Y d j A ρ E τ h : M.Domain) : Prop where
  image : Ra_image_union_d j ρ τ
  small : ∀ {a a' p p' q W T}, M.mem a ρ → M.MemberSubset ω a → Rd_entry_d a a' j →
    Rd_entry_d p p' j → KPair_d M p q h → Rth_positive_d l ω c X A ρ a p W →
    Rth_positive_d l ω b Y E τ a' p' T → M.mem W X → M.mem T Y ∧ Rst_image_d j W T
  moving : Ew_weak_d d X Y → ∀ {ζ ζ' p p' q W T}, M.mem ζ ρ → M.IsLimitOrdinal ζ →
    Ra_image_union_d j ζ ζ' → Rd_entry_d p p' j → KPair_d M p q h →
    Rth_positive_d l ω c X A ρ ζ p W → Rth_positive_d l ω b Y E τ ζ' p' T →
    (∀ a, M.mem a ζ → M.MemberSubset ω a → ∃ Q, M.mem Q X ∧ Rth_positive_d l ω c X A ρ a p Q) →
      M.mem T Y → M.mem W X

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

theoremₛ Eu_action_d.next_l (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ τ)
    (gen : Rp_gen_d ω ρ act.quot.source.model kind h) :
    Eu_next_d k ω c X b Y d j A ρ E τ h := by
  refine ⟨img,?_,?_⟩
  · intro a a' p p' q W T ar wa aa pp key src tab wx
    exact act.small_table_l Z top dst keep img aa pp src tab gen ar wa key wx
  intro weak ζ ζ' p p' q W T zr lim move pp key src tab
  exact act.moving_l Z top dst keep img pp lim move src tab weak zr key gen

end YesMetaZFC.SetTheory.LargeCardinal
