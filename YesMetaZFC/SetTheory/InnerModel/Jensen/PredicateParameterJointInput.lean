import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeCommonInput

/-! # 纯公式的共同默认值恰给出原先两份见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j x y a b A n t h H D q p u v w α B : M.Domain}
variable {s σ θ K ω' : M.Domain}

/-- 一级使用任一哑实参，后继语言使用前一级的真理论。 -/
abbrev Rj_arg_d (X : M.Domain) (g : Ru_kind M) (w : M.Domain) : Prop :=
  match g with
  | .one => M.mem w X
  | .step _ _ D σ => Rg_input_d X D σ w

def Rj_joint_d (X : M.Domain) (g : Ru_kind M) (j : M.Domain) : Prop :=
  ∀ x y, M.mem x X → M.mem y X →
    ((∃ v, Rj_arg_d X g v ∧ Rj_split_d X g.uses_table j v x y) ↔ Rj_arg_d X g x ∧ Rj_arg_d X g y)

/-- 对每一对给定的默认值，共同输入的存在性恰好等于两者分别合法，
且从共同输入中读出的参数必须是原参数。 -/
def Rp_joint_d (X : M.Domain) (g : Ru_kind M) (j : M.Domain) : Prop :=
  ∀ p q x y, M.mem p X →
    ((∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Rp_parts_d X g.uses_table j v q x y) ↔
      q = p ∧ Rp_default_d X g p x ∧ Rp_default_d X g p y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ rp_joint_one_l (hw : M.IsOmega ω) : ∃ j, M.mem j ω ∧ Rp_joint_d X .one j := by
  haveₛ⟨j,_,jw⟩ := hw.1.1
  refine ⟨j,jw,fun p q x y px => ?_⟩
  change (∃ v, M.mem v X ∧ v = p ∧ v = q ∧ x = q ∧ y = q) ↔ q = p ∧ x = p ∧ y = p
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨q,px,rfl,rfl,h⟩

include Z

/-- 合并两份理论见证所需的低输入读取号可先于两个模型选定。 -/
theoremₛ rg_joint_l (hw : M.IsOmega ω) (n : M.Domain) :
    ∃ j, M.mem j ω ∧ ∀ {α A X θ c B R D σ}, M.IsOrdinal α → Ja_value_d A α X →
      Ra_height_d θ X → Spred_d I c X B R → Ra_closed_d B X →
      Rg_level_d k ω c X θ n D σ → Rj_joint_d X (.step θ n D σ) j := by
  haveₛ⟨j,jw,col⟩ := rth_readers_l Z hw n
  refine ⟨j,jw,?_⟩
  intro α A X θ c B R D σ oa lx ht hs cl layer
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have wx := sx _ layer.wide
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  haveₛ⟨H,plot⟩ := rth_plot_l Z ω c X θ n
  haveₛ⟨t,tX,label,read⟩ := col ot tx oa lx hs cl layer.theory plot
  intro x y _ _
  constructor
  · rintro ⟨u,input,ω',_,s,_,hw',hit,ab,ac⟩
    obtain rfl := (omega0_iff_l K hw).mp hw'
    obtain rfl := label.unique_l Z hit
    exact ⟨ab.sound_l Z hw ot tr plot read layer.theory input,
      ac.sound_l Z hw ot tr plot read layer.theory input⟩
  rintro ⟨ib,ic⟩
  haveₛ⟨a,ia,ab,ac⟩ := layer.join_l Z hw ot tx oa lx plot read ib ic
  exact ⟨a,ia,ω,wx,t,tX,(omega0_iff_l K hw).mpr rfl,label,ab,ac⟩

theoremₛ Rg_level_d.joint_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ) :
    ∃ j, M.mem j ω ∧ Rp_joint_d X (.step θ n D σ) j := by
  haveₛ⟨j,jw,both⟩ := rg_joint_l Z hw n
  have join := both oa lx ht hs cl layer
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  refine ⟨j,jw,fun p q x y px => ?_⟩
  constructor
  · rintro ⟨v,_,⟨u,input,tag⟩,a,_,b,bx,c,cx,⟨key,left,right⟩,hit⟩
    obtain ⟨rfl,rfl⟩ := I.injective tag key
    haveₛ⟨ib,ic⟩ := (join b c bx cx).mp ⟨u,input,hit⟩
    exact ⟨rfl,⟨b,ib,left⟩,c,ic,right⟩
  rintro ⟨rfl,⟨b,ib,left⟩,c,ic,right⟩
  have bx := ib.mem_l Z cl.1 sx
  have cx := ic.mem_l Z cl.1 sx
  haveₛ⟨a,ia,split⟩ := (join b c bx cx).mpr ⟨ib,ic⟩
  have ax := Rg_input_d.mem_l Z cl.1 sx ia
  haveₛ⟨v,vx,tag⟩ := cl.1.pair_l k px ax
  exact ⟨v,vx,⟨a,ia,tag⟩,a,ax,b,bx,c,cx,⟨tag,left,right⟩,split⟩

end YesMetaZFC.SetTheory.InnerModel
