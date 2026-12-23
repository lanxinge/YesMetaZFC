import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedTerms

/-! # 同一序数界上的升阶生成与缺表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P y A n h D p α E B Q ρ κ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) (px : M.mem p X)
include Z hw oa lx hs cl px
variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior
variable (layer : Rg_level_d k ω c X θ n D ρ) (key : KPair_d M p Q h)
include layer key

/-- 从 h 在本级的单值生成，得到 ⟨Q,h⟩ 在高一行的单值生成。
序数支持的界 κ 可以小于理论投射，也可以等于整个高度。 -/
theoremₛ Rk_prev_d.next_gen_l (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset κ X)
    (gen : Rp_gen_d ω κ hs g h) : Rp_gen_d ω κ hs (.step θ n D ρ) p := by
  haveₛ⟨_,_,_,_,_,hu,ux⟩ := layer.initial
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have test := rz_value_l Z (g := g) hw oa lx hs px key
  have ask := prior.fixed_raise_l Z hw oa lx hs cl px layer.wide (low _ layer.wide)
    (layer.theory.unfold_l.2.1.2 _ layer.wide) (Φ := Rp_value_d k hs g h) test
  intro y yx
  haveₛ⟨P,Px,fin,bound,one⟩ := (gen y yx).uniform_l Z hw oa lx hs cl lim sub
  exact ask.term_l Z hw oa lx hs px θ n low lim sub Px fin bound one

/-- 特别地，在本级投射处，高一行对任意附加参数 Q 都缺少整表。 -/
theoremₛ Rk_prev_d.next_missing_l (next : Rth_next_d k ω c X θ D ρ E)
    (gen : Rp_gen_d ω ρ hs g h) : ¬ Rp_data_d E ρ Q h := by
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp layer.wide).1
  have low : M.MemberSubset ρ X := fun _ h => ux _ ((hu _).mp h).1
  have names := prior.next_gen_l Z hw oa lx hs cl px layer key lim low gen
  exact names.no_data_l Z hw oa lx hs low next lim key low

end YesMetaZFC.SetTheory.InnerModel
