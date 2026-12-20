import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredExpression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredPoint

/-! # 添入一个新点的标准形

C = {F(⟨p,z⟩) | p ∈ A，F ∈ Pₙ}。配对时把两个旧参数放入同一参数，
再将两个程序改写为从该参数的不同坐标读入。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n A z : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_mclosed_d.adjoin_l (t : Ra_measured_m k ω d U W Y P)
    (nw : M.mem n ω) (h : Ra_mclosed_d W P n A) (wa : M.MemberSubset ω A) (zw : M.mem z W) :
    ∃ C, M.MemberSubset A C ∧ M.mem z C ∧ Ra_mclosed_d W P n C ∧
      ∀ x, M.mem x C → ∃ p, M.mem p A ∧ ∃ F, Rd_entry_d n F P ∧ Ra_section_d W F p z x := by
  obtainₛ C,read := ⟪x ∈ W | ∃ p ∈ A, ∃ F, rd_entry0_sat_l(n,F,P) ∧ Ra_section_d(W,F,p,z,x)⟫
  have get {x} (xc : M.mem x C) := ((read x).mp xc).2
  have cw : M.MemberSubset C W := fun x xc => ((read x).mp xc).1
  have put {p F x} (pa : M.mem p A) (nf : Rd_entry_d n F P) (hx : Ra_section_d W F p z x) :
      M.mem x C := by
    obtain_dep ⟨q,qw,tag,qx⟩ := hx
    exact (read x).mpr ⟨((t.bound_l Z nf).bound_l qx).2,p,pa,F,nf,q,qw,tag,qx⟩
  have base := t.base_l Z
  obtain_dep ⟨l,nl,left⟩ := t.coord_l Z nw true
  obtain_dep ⟨r,nr,right⟩ := t.coord_l Z nw false
  have ac : M.MemberSubset A C := by
    intro p pa
    obtain_dep ⟨q,qw,pz⟩ := base.closed.pair_l k (h.1 _ pa) zw
    exact put pa nl ⟨q,qw,pz,left.value_l qw pz⟩
  have app {F x y} (nf : Rd_entry_d n F P) (xc : M.mem x C) (xy : Rd_entry_d x y F) :
      M.mem y C := by
    obtain_dep ⟨p,pa,G,ng,q,qw,pz,qx⟩ := get xc
    obtain_dep ⟨H,nh,comp⟩ := t.comp_l Z ng nf
    exact put pa nh ⟨q,qw,pz,comp qx xy⟩
  have pair : ∀ ⦃x y⦄, M.mem x C → M.mem y C → ∃ p, M.mem p C ∧ KPair_d M p x y := by
    intro x y xc yc
    obtain_dep ⟨a,aa,F,nf,u⟩ := get xc
    obtain_dep ⟨b,ba,G,ng,v⟩ := get yc
    obtain_dep ⟨p,pa,ab⟩ := h.2.1.pair_l k aa ba
    obtain_dep ⟨L,i,first⟩ := t.pad_l Z nf true
    obtain_dep ⟨R,j,last⟩ := t.pad_l Z ng false
    obtain_dep ⟨H,nh,zip⟩ := t.zip_l Z i j
    obtain_dep ⟨q,qw,pz,qx⟩ := first (h.1 _ pa) zw ab u
    obtain_dep ⟨_,_,pz',qy⟩ := last (h.1 _ pa) zw ab v
    obtain_dep ⟨s,xy⟩ := I.total x y
    exact ⟨s,put pa nh ⟨q,qw,pz,zip qx (I.unique pz' pz ▸ qy) xy⟩,xy⟩
  obtain_dep ⟨q,qw,nz⟩ := base.closed.pair_l k (h.1 _ (wa _ nw)) zw
  exact ⟨C,ac,put (wa _ nw) nr ⟨q,qw,nz,right.value_l qw nz⟩,
    ⟨cw,t.rud_l Z h.2.1 wa ac cw pair (fun _ _ => app (t.eval_l Z nw)),
     fun _ nf _ xc _ => app nf xc⟩,fun _ xc => get xc⟩

end YesMetaZFC.SetTheory.InnerModel
