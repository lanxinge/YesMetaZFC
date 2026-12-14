import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverOperationTable

/-! # 内部有限元表无法重放失去覆盖的整条像

运算的值域可以是任意 K 集合，不必传递、满足某片段或者是 Jensen 层。
只传递每次运算；代表关系不要求函数性、满射性或本身属于 K。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A s q X m : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)

variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ) (bound : Dj_hit_d k ω μ j s)
  {Y D G : K.Domain} (fn : K.IsSetFunctionFromTo J G D Y)
  (qy : M.mem q Y.val)
include hw inf g bound fn qy

theoremₛ Dj_lift_d.no_operation_l
    (all : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j →
      ∃ n f t p, M.mem n ω ∧ M.IsSetFunctionFromTo I f n Y.val ∧ M.mem t ω ∧
        (∀ i z, Rd_entry_d i z f → z = q ∨ ∃ u, M.mem u s ∧ Rd_entry_d u z j) ∧
        KPair_d M p t f ∧ Rd_entry_d p y G.val) : False := by
  obtain_dep ⟨T,ct,small,hit⟩ := bound
  obtain_dep ⟨H,ch,sz,_,closed,qh,keep⟩ := dj_operation_cover_l C hw inf fn ct small qy
  refine g.large ⟨H,ch,sz,fun x xe y xy => ?_⟩
  obtain_dep ⟨n,f,t,p,nw,fs,tw,args,tag,py⟩ := all x xe y xy
  refine closed y ⟨n,f,t,p,nw,⟨fs.1,fs.2.1,?_⟩,tw,tag,py⟩
  intro i ii
  obtain_dep ⟨z,zy,iz⟩ := fs.2.2 i ii
  refine ⟨z,?_,iz⟩
  rcases args i z iz with rfl | ⟨u,us,uz⟩
  · exact qh
  exact keep z zy (hit u us z uz)

theoremₛ Dj_lift_d.no_skolem_transfer_l {U p}
    (gen : Ra_generated_d k ω U X s p) (pq : Rd_entry_d p q m)
    (seed : ∀ x, M.mem x s → ∃ y, Rd_entry_d x y j ∧ M.mem y Y.val ∧ Rd_entry_d x y m)
    (recover : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j →
      ∃ u, M.mem u X ∧ ∀ z, Rd_entry_d u z m → z = y)
    (step : ∀ R a L, Ra_cut_d U X R → M.IsOrdinal a → Ra_order_value_d R a X L →
      ∀ P H, M.MemberSubset P X → M.MemberSubset H Y.val →
        (∀ u, M.mem u P → ∃ z, M.mem z H ∧ Rd_entry_d u z m) →
        ∀ x, Ra_sw_value_d k ω R X L P x →
          ∃ y, Rd_entry_d x y m ∧ (M.mem y H ∨ Fc_value_d I ω ω G.val H y)) : False := by
  obtain_dep ⟨R,a,L,T,cut,oa,ord,add,hull⟩ := gen
  obtain_dep ⟨V,cv,sm,hit⟩ := bound
  obtain_dep ⟨H,ch,sz,sub,closed,qh,keep⟩ := dj_operation_cover_l C hw inf fn cv sm qy
  obtainₛ P,read := ⟪x ∈ X | ∃ y ∈ H, rd_entry0_sat_l(x,y,m)⟫
  have px : M.MemberSubset P X := fun x xp => ((read x).mp xp).1
  have tp : M.MemberSubset T P := by
    intro x xt
    refine (read x).mpr ⟨hull.1 x xt,?_⟩
    rcases (add x).mp xt with xs | rfl
    · obtain_dep ⟨y,xy,yy,edge⟩ := seed x xs
      exact ⟨y,keep y yy (hit x xs y xy),edge⟩
    exact ⟨q,qh,pq⟩
  have back : Ra_sw_closed_d k ω R X L P := by
    refine ⟨px,?_⟩
    intro u up r n F t form i iw b bw f fs x xx val
    obtain_dep ⟨y,xy,ar⟩ := step R a L cut oa ord P H px sub
      (fun u h => ((read u).mp h).2) x ⟨u,up,r,n,F,t,form,i,iw,b,bw,f,fs,xx,val⟩
    exact (read x).mpr ⟨xx,y,ar.elim id (closed y),xy⟩
  refine g.large ⟨H,ch,sz,fun x xe y xy => ?_⟩
  obtain_dep ⟨u,ux,value⟩ := recover x xe y xy
  obtain_dep ⟨_,z,zh,uz⟩ := (read u).mp (hull.2.2 P tp back u ux)
  exact value z uz ▸ zh

end YesMetaZFC.SetTheory.InnerModel
