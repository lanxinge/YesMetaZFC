import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftStep
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeAction

/-! # 实际正次数作用的复制及其失败原因
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' g P P' i y δ A V n h H D D' : M.Domain}
variable {F F' p α β μ E E' B B' J L s c' U G N V' H' U' A' ρ σ : M.Domain}
variable {τ S' π ν θ L' G' α' R' K J' l e' j' μ' : M.Domain}

/-- 一次复制后实际可继续使用的理论。若有低名字，先保留完整的块初等性
和上确界以下全部真表。真表的保证范围小于投射时另给出逐参数反例。 -/
def Ilc_outcome_d (l : M.Models KP) (ω n θ β ρ α α' j τ D μ D' μ' : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (sy : Spred_d (kp_pair_l l) e Y B S)
    (su : Spred_d (kp_pair_l l) c' U A' R') (sv : Spred_d (kp_pair_l l) e' U' B' S') : Prop :=
  Ili_missing_d l ω θ n sx ∨ Ili_missing_d l ω β n sy ∨
    (Ej_degree_d l ω n ρ α α' j τ D D' μ' su sv ∧
      ∃ ν, Ra_image_union_d j ρ ν ∧ Rth_lift_d τ D ν D' μ' ∧
        (ν = μ ∨ (M.mem ν μ ∧ ∀ p, M.mem p X → ¬ Rp_row_gen_d l ω θ n ρ sx p)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (src : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j g) (dst : Eu_action_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' j' h)
include Z src dst
variable (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (lev : Rth_level_d k ω c X θ n E ρ) (out : Rth_level_d k ω e Y β n E' σ)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (lift : Rth_lift_d π E ρ E' σ)
    (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
    (hu : Ra_height_d α U) (hu' : Ra_height_d α' U')
    (low : Rth_level_d k ω c' U α n D μ) (upper : Rth_level_d k ω e' U' α' n D' μ')
include hx hy tag tag' lev out map dd sub lift inj push hu hu' low upper

/-- 同行正次数作用的复制。输入只要求有界图移动真表并与测度的正测试相容。
不预设任一商的投射计算成功，也不要求两边已给出生成参数。 -/
theoremₛ Eu_action_d.copy_l :
    ∃ τ, Ej_copy_d k ω L L' π s j j' τ src.quot.target dst.quot.target ∧
      Ilc_outcome_d k ω n θ β ρ α α' j τ D μ D' μ'
      src.quot.source.model dst.quot.source.model src.quot.target dst.quot.target := by
  have top := src.shift_row_l Z hx tag lev
  have high := dst.shift_row_l Z hy tag' out
  have shift := ej_map_l Z src.quot.source dst.quot.source map dd sub tag tag' lev out top.low lift
  haveₛ⟨N,τ,motion,sq,copy⟩ := shift.copy_l Z src dst inj push
  refine ⟨τ,copy,?_⟩
  rcases src.low_names_l Z hx tag with names | miss
  case inr => exact .inl miss
  rcases dst.low_names_l Z hy tag' with more | miss
  case inr => exact .inr (.inl miss)
  have degree := motion.degree_l Z src dst shift inj push tag tag' top high lift hu hu'
    low upper names more sq (copy.first.s0_l I)
  haveₛ⟨ν,lim,img,_⟩ := src.sup_l Z top
  refine .inr (.inr ⟨degree,ν,img,degree.tables ν img,?_⟩)
  haveₛ⟨⟨_,_,_,_,_,_,oa,lu⟩,_⟩ := src.quot.level_l Z
  haveₛ⟨_,uu⟩ := src.quot.target.1.2.1
  have ot := (hu.nonempty_limit_l Z oa lu uu).1
  have below := src.sup_le_l Z top hu low (src.shift_keep_l Z tag top hu low names) img
  rcases KP.ordinal_trichotomy_l k lim.1 (low.unfold_l.2.1.ordinal_l ot) with eq | small | large
  · exact .inl eq
  case inr.inr => exact (KP.mem_irrefl_d k μ (below _ large)).elim
  refine .inr ⟨small,fun p px gen => ?_⟩
  haveₛ⟨_,_,ox,lx,_⟩ := src.quot.order
  have ord := (hx.nonempty_limit_l Z ox lx px).1
  rcases src.grade_l Z hu tag top names with grades | fail
  · have eq := ((grades (.inr rfl) lev low).upper rfl).2.1
    have same := Z.1.eq_of_same_members ν μ fun i => (img i).trans (eq i).symm
    exact KP.mem_irrefl_d k μ (same ▸ small)
  haveₛ⟨y,yx,no⟩ := fail p px
  exact no (gen.read_l Z src.quot.source.omega ord src.quot.source.model tag y yx)

end YesMetaZFC.SetTheory.LargeCardinal
