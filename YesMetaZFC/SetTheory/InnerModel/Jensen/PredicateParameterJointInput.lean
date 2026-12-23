import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeCommonInput

/-! # 纯公式的共同默认值恰给出原先两份见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j x y a b A n t h H D q p u v α B s : M.Domain}
variable {σ θ K ω' : M.Domain}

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

theoremₛ Rg_level_d.joint_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ) :
    ∃ j, M.mem j ω ∧ Rp_joint_d X (.step θ n D σ) j := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have wx := sx _ layer.wide
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  haveₛ⟨H,plot⟩ := rth_plot_l Z ω c X θ n
  haveₛ⟨t,j,tX,jw,label,read⟩ := plot.reader_l Z hw ot tx oa lx hs cl layer.theory
  refine ⟨j,jw,fun p q x y px => ⟨?_,?_⟩⟩
  · rintro ⟨v,_,⟨u,input,tag⟩,ω',_,s,_,a,_,b,_,c,_,⟨hw',key,left,right⟩,hit,ab,ac⟩
    obtain rfl := (omega0_iff_l K hw).mp hw'
    obtain rfl := label.unique_l Z hit
    obtain ⟨rfl,rfl⟩ := I.injective tag key
    exact ⟨rfl,⟨b,ab.sound_l Z hw ot tr plot read layer.theory input,left⟩,
      c,ac.sound_l Z hw ot tr plot read layer.theory input,right⟩
  rintro ⟨rfl,⟨b,ib,left⟩,c,ic,right⟩
  haveₛ⟨a,ia,ab,ac⟩ := layer.join_l Z hw ot tx oa lx plot read ib ic
  have ax := ia.mem_l Z cl.1 sx
  haveₛ⟨v,vx,tag⟩ := cl.1.pair_l k px ax
  exact ⟨v,vx,⟨a,ia,tag⟩,ω,wx,t,tX,a,ax,b,ib.mem_l Z cl.1 sx,c,ic.mem_l Z cl.1 sx,
    ⟨(omega0_iff_l K hw).mpr rfl,tag,left,right⟩,label,ab,ac⟩

end YesMetaZFC.SetTheory.InnerModel
