import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSupportBound
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterProgram

/-! # 固定参数的本级统一求值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j f P i y a b r A n z F p u v α η m : M.Domain}
variable {B Q s W ρ K l : M.Domain}

/-- 同一求值关系。P 编码程序、槽号以及低序数实参，
固定参数 p 和本级的理论见证只在求值时提供。 -/
def Rp_value_d (l : M.Models KP) (hs : Spred_d (kp_pair_l l) c X B R)
    (g : Ru_kind M) (p P z : M.Domain) : Prop :=
  ∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Rp_eval_d l hs z P v

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把不同元素各自的单值定义编成一个实际程序。赋值只需枚举
原来的有限支持并追加一个严格上界。 -/
theoremₛ Rp_term_d.program_l (hw : M.IsOmega ω)
    (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) {g : Ru_kind M}
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (term : Rp_term_d ω ρ hs g p y) :
    ∃ a i s, Rp_key_d k ω ρ a i s ∧ ∀ z, M.mem z X →
      ((∃ u, M.mem u X ∧ Rp_default_d X g p u ∧ Ssk_wit_d I ω c X u a i s z) ↔ z = y) := by
  haveₛ⟨P,Px,fin,sub,Φ,⟨φ,pr,hc,read⟩,one⟩ := term
  haveₛ⟨b,br,pb,_⟩ := rp_support_bound_l Z hw lim fin sub
  haveₛ⟨v,vw,len⟩ := fin
  haveₛ⟨m,f,mw,_,en⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) vw len
  haveₛ⟨a,n,F,r,i,j,code,iw,jw,succ,compile⟩ := pr_s1_finite_value_l I Z hw mw pr hc
  haveₛ⟨s,fn,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem mw) succ
    (en.1.1.mono_target_l I sub) br
  have key : Rp_key_d k ω ρ a i s := ⟨n,F,r,j,code,iw,jw,fn⟩
  refine ⟨a,i,s,key,fun z zx => Iff.trans ?_ (one z zx)⟩
  refine exists_congr fun u => and_congr_right fun ux => and_congr_right fun _ => ?_
  have law := compile en.1.1 en.2 pb (fn.mono_target_l I low) (fun _ _ => app _ _) hs tr ux Px ⟨z,zx⟩
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
    ⟨fun l => [⟨z,zx⟩,⟨P,Px⟩,⟨u,ux⟩].get l,fun _ => ⟨u,ux⟩⟩
  exact law.trans (read η)

/-- 反向将内部程序装入一个低序数有限集，使用同一求值公式。 -/
theoremₛ Rp_key_d.value_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M}
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (key : Rp_key_d k ω ρ a i s) (one : ∀ z, M.mem z X →
      ((∃ u, M.mem u X ∧ Rp_default_d X g p u ∧ Ssk_wit_d I ω c X u a i s z) ↔ z = y)) :
    ∃ Q, M.mem Q X ∧ Finite_d I ω Q ∧ M.MemberSubset Q ρ ∧
      ∀ z, M.mem z X → (Rp_value_d k hs g p Q z ↔ z = y) := by
  haveₛ⟨W,Q,wx,qx,fq,qr,label⟩ := key.support_l Z hw oa lx lim low
  obtain ⟨_,_,_,_,code,iw,_⟩ := key
  refine ⟨Q,qx,fq,qr,fun z zx => Iff.trans ?_ (one z zx)⟩
  exact exists_congr fun u => and_congr_right fun ux => and_congr_right fun _ =>
    Rp_eval_d.value_l Z hw oa lx hs cl label wx ux zx code iw

/-- 各个值原本允许使用不同的公式。内部编译把公式、有限参数枚举
及其规范上界打包成一个新的有限序数集，固定求值式对所有值通用。 -/
theoremₛ Rp_term_d.uniform_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X) {g : Ru_kind M}
    (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ X)
    (term : Rp_term_d ω ρ hs g p y) :
    ∃ Q, M.mem Q X ∧ Finite_d I ω Q ∧ M.MemberSubset Q ρ ∧
      ∀ z, M.mem z X → (Rp_value_d k hs g p Q z ↔ z = y) := by
  haveₛ⟨a,i,s,key,one⟩ := term.program_l Z hw hs (ja_value_trans_l K lx) lim low
  exact key.value_l Z hw oa lx hs cl lim low one

end YesMetaZFC.SetTheory.InnerModel
