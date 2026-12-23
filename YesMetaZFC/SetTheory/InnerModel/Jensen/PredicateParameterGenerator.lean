import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterComposite

/-! # 单值程序的有限低支持合并
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S j d P i y a A V z t h p v w α B Q : M.Domain}
variable {s T U W ρ K a₀ a₁ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在本级的一份单值定义之后运行支撑程序。两条公式允许各自询问低级理论。
合并后只有一个集合参数 p 和一份有限序数支持 S。 -/
theoremₛ Rp_term_d.apply_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) {g : Ru_kind M} (low : g.low X)
    (lim : M.IsLimitOrdinal ρ) (rx : M.MemberSubset ρ X) (px : M.mem p X) (hx : M.mem h X)
    (jw : M.mem j ω) (joint : Rp_joint_d X g j)
    (term : Rp_term_d ω ρ hs g p h) (key : Rp_key_d k ω ρ a i s)
    (last : ∀ z, M.mem z X → (Rp_compute_d hs g z h a i s ↔ z = y)) :
    Rp_term_d ω ρ hs g p y := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have nat : M.MemberSubset ω X := fun _ w => rx _ (hw.subset_limitOrdinal k lim _ w)
  haveₛ⟨P,Px,fp,pr,Φ,test,first⟩ := term
  haveₛ⟨W,Q,wx,qx,fq,qr,tag⟩ := key.support_l Z hw oa lx lim rx
  haveₛ⟨V,T,vx,tx,ft,tρ,pair⟩ := ja_np_exists_l Z hw oa lx lim nat rx Px qx fp fq pr qr
  have fj : Finite_d I ω j := ⟨j,jw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have jr := lim.1.transitive _ (hw.subset_limitOrdinal k lim _ jw)
  haveₛ⟨U,S,ux,sx,fin,sub,pack⟩ := ja_np_exists_l Z hw oa lx lim nat rx (nat _ jw) tx fj ft jr tρ
  refine ⟨S,sx,fin,sub,Rp_merge_d k hs g.uses_table Φ,rp_merge_l Z hs tr test g.uses_table,fun z zx => ?_⟩
  have line := Rp_chain_d.read_l Z hs tr cl low hw joint wx tag px zx (P := P) (Φ := Φ)
  refine Iff.trans ?_ (last z zx)
  constructor
  · rintro ⟨v,vX,d,_,_,_,_,_,_,_,_,_,_,_,_,⟨a₀,a₁⟩,both⟩
    obtain ⟨rfl,rfl⟩ := pack.unique_l Z hw a₀
    obtain ⟨rfl,rfl⟩ := pair.unique_l Z hw a₁
    haveₛ⟨t,tX,val,hit⟩ := line.mp ⟨v,vX,d,both⟩
    exact (first _ tX).mp val ▸ hit
  intro hit
  haveₛ⟨v,vX,d,both⟩ := line.mpr ⟨h,hx,(first _ hx).mpr rfl,hit⟩
  exact ⟨v,vX,d,U,ux,j,nat _ jw,T,tx,V,vx,P,Px,Q,qx,⟨pack,pair⟩,both⟩

end YesMetaZFC.SetTheory.InnerModel
