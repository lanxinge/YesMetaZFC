import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramClub

/-! # 在一个新小子集处取首次缺失的纯理论

同一计算适用于原载体和压扁载体。输出包含一张实际缺失的表和每个较低级
在旧层中的全部有界截面。若首次缺失不是第零行，还能定位名字不足的障碍。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

/-- 可定义子集首次离开载体时，纯理论给出的缺失、下界及旧层闭包。 -/
structure Rth_first_d (l : M.Models KP) (ω c X B θ U ν κ n D ρ : M.Domain) : Prop where
  drop : Rth_drop_d l ω c X θ κ n D ρ
  missing : ∃ p t, M.mem p X ∧ Rth_table_d l ω c X θ n ρ p t ∧ ¬ M.mem t X
  positive : ∀ i, M.mem i n → Ra_closed_d B U ∧
    ((∃ C, Ra_approach_d l κ ν U C) ∨
      ∀ p, M.mem p X → ∃ y, M.mem y X ∧ ¬ M.mem y U ∧ ∀ w, M.mem w U → ¬ Rnm_name_d l X B p w y)
  lower : ∀ i, M.mem i n → ∀ G σ, Rth_level_d l ω c X θ i G σ →
    M.MemberSubset ν σ ∧
    (∀ a z, M.mem a ν → M.mem z X → ∃ Q, M.mem Q U ∧ Rth_table_d l ω c X θ i a z Q) ∧
    ∀ z, M.mem z X → ∃ Q e S, Rth_table_d l ω c X θ i ν z Q ∧ Ra_closed_d Q U ∧
      Spred_d (kp_pair_l l) e U Q S ∧ ((∃ C, Ra_approach_d l κ ν U C) ∨
        ∀ E, M.mem E U → ∀ W, Ra_def_subset_d (kp_pair_l l) ω e U E W → M.mem W U)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_def_subset_d.first_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (oa : M.IsOrdinal α) (lx : Ja_value_d V α X) (ot : M.IsOrdinal θ)
    (tx : M.MemberSubset θ X) (nt : M.MemberSubset ν θ) (hs : Spred_d I c X B R)
    (defW : Ra_def_subset_d I ω c X κ W) (out : ¬ M.mem W X) :
    ∃ n D ρ, Rth_first_d k ω c X B θ U ν κ n D ρ := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨n,D,ρ,drop⟩ := defW.project_l Z hw ot tr cl tx hs (nt κ kn) out
  obtain_dep ⟨_,p,px,t,tab,no⟩ := drop.missing_l Z hw ot (nt κ kn)
  refine ⟨n,D,ρ,drop,⟨p,t,px,tab,no⟩,fun i h => ?_,fun i h G σ g => ?_⟩
  · exact ⟨drop.amenable_l Z hw lim lu ht kn num ux old oa lx hs h ot,
      drop.names_l Z hw lim lu ht kn num ux old tr cl hs ot h ((ht κ).mp kn).1 defW
        (fun wu => out (ux W wu))⟩
  · have lower := drop.previous_l Z hw ot tx oa lx hs lim lu ht ux nt num h g
    exact ⟨lower,fun a z an zx =>
      g.low_table_l Z hw lim lu ht kn num ux old oa lx ot an (lower a an) zx,
      fun _ zx => g.closed_master_l Z hw lim lu ht kn num ot oa lx ux old lower zx⟩

end YesMetaZFC.SetTheory.InnerModel
