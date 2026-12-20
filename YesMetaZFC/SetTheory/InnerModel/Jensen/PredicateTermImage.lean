import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermDefinition

/-! # 有限项求值沿初等图交换

只在源层作项归纳。目标可能有不在像中的新记录，因而逐指令重建求值，
不直接搬运整张求值表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A c R Y B d S j G H p q x u y v : M.Domain}

namespace Spred_s0map_d
section
variable (k : M.Models KP) (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
  (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

theoremₛ sop_l (n : Nat) (pq : Rd_entry_d p q j) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) :
    Sop_d (kp_pair_l k) n p x y ↔ Sop_d (kp_pair_l k) n q u v := by
  let ρ (a b t : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => t)),fun _ => t⟩
  let φ := sop0_m n (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read a b t : Formula.satisfies (ρ a b t) φ ↔ Sop_d (kp_pair_l k) n a b t := sop0_sat_l k n ..
  exact (read p x y).symm.trans ((f.base_l _ k sx sy tx ty (p := φ) (sop0_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) _ _ (Fin.cases pq (Fin.cases xu (fun _ => yv)))).trans (read q u v))

theoremₛ tm_var_l (pq : Rd_entry_d p q j) (h : Ra_tm_var_d k X p) : Ra_tm_var_d k Y q := by
  rintro ⟨a,_,b,_,head⟩
  obtain_dep ⟨n,hn,op⟩ := head.op_l
  obtain_dep ⟨t,z,nz,ab,zt⟩ := op
  obtain_dep ⟨_,_,_,st,_⟩ := f.kpair_preimage_l k sx sy tx ty pq zt
  obtain_dep ⟨u,v,ua,vb,_⟩ := f.kpair_preimage_l k sx sy tx ty st ab
  exact h ⟨u,f.inject.1.input_mem_of_pairMember ua,v,f.inject.1.input_mem_of_pairMember vb,
    ra_tm_head_l hn ((f.sop_l k sx sy tx ty n pq ua vb).mpr ⟨t,z,nz,ab,zt⟩)⟩

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y)
  (fn : M.IsSetFunctionFromTo I H Y Y) (comm : Ra_comm_d j G H)
include sx sy f tx ty cy fn comm

theoremₛ tm_l (pq : Rd_entry_d p q j) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j)
    (val : Ra_tm_d k X G p x y) : Ra_tm_d k Y H q u v := by
  have out {s t} (st : Rd_entry_d s t j) := f.inject.1.output_mem_of_pairMember st
  apply ra_tm_induction_l Z tx (fun a => ∀ b s t z w,
    Rd_entry_d a b j → Rd_entry_d s t j → Rd_entry_d z w j →
    Ra_tm_d k X G a s z → Ra_tm_d k Y H b t w) ?_ ?_ ?_
    p (f.inject.1.input_mem_of_pairMember pq) q x u y v pq xu yv val
  · obtainₛ D,read := ⟪a ∈ X | ∀ b s t z w, rd_entry0_sat_l(a,b,j) → rd_entry0_sat_l(s,t,j) →
      rd_entry0_sat_l(z,w,j) → Ra_tm_d(X,G,a,s,z) → Ra_tm_d(Y,H,b,t,w)⟫
    exact ⟨D,read⟩
  · intro a _ var b s t z w ab st zw h
    have eq := h.var_l tx var
    subst z
    obtain rfl := f.inject.1.1.2 s t w st zw
    exact ra_tm_var_l cy (out ab) (out st) (f.tm_var_l k sx sy tx ty ab var)
  intro r a b _ ax bx ha hb n hn op r' s t z w rr st zw h
  obtain_dep ⟨a',_,aa⟩ := f.inject.1.2.2 a ax
  obtain_dep ⟨b',_,bb⟩ := f.inject.1.2.2 b bx
  have op' := (f.sop_l k sx sy tx ty n rr aa bb).mp op
  apply ra_tm_build_l ty cy (out rr) (out st) (out zw) op'
  have body := h.read_l tx hn op
  match n with
  | 0 =>
    have eq : z = a := body
    subst z
    exact f.inject.1.1.2 a w a' zw aa
  | 1 =>
    obtain_dep ⟨l,r,hl,hr,pair⟩ := body
    obtain_dep ⟨l',_,ll⟩ := f.inject.1.2.2 l (hl.mem_l tx).2.2
    obtain_dep ⟨r',_,rl⟩ := f.inject.1.2.2 r (hr.mem_l tx).2.2
    exact ⟨l',r',ha _ _ _ _ _ aa st ll hl,hb _ _ _ _ _ bb st rl hr,(f.kpair_l k sx sy tx ty ll rl zw).mp pair⟩
  | 2 =>
    obtain_dep ⟨l,hl,hr⟩ := body
    obtain_dep ⟨l',_,ll⟩ := f.inject.1.2.2 l (hl.mem_l tx).2.2
    exact ⟨l',ha _ _ _ _ _ aa st ll hl,hb _ _ _ _ _ bb ll zw hr⟩
  | 3 =>
    obtain_dep ⟨w',_,tw⟩ := fn.2.2 t (out st)
    have eq := f.inject.1.1.2 z w w' zw (comm s t z w' st body tw)
    exact eq.symm ▸ tw
  | 4 => exact (f.rud_l I k sx sy tx ty .union st st st zw).mp body
  | _ + 5 => omega

/-- 两端统一求值图的交换性，包括非序对输入。 -/
theoremₛ tm_graph_l {P Q} (gx : Ra_tm_graph_d k X G P) (gy : Ra_tm_graph_d k Y H Q) : Ra_comm_d j P Q := by
  intro a b s t ab as' bt
  obtain_dep ⟨w,_,sw⟩ := f.inject.1.2.2 s (gx.1.output_mem_of_pairMember as')
  have eq : w = t := by
    rcases gx.2 a s as' with ⟨p,px,x,xx,code,val⟩ | ⟨bad,rfl⟩
    · obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p px
      obtain_dep ⟨u,uy,xu⟩ := f.inject.1.2.2 x xx
      have code' := (f.kpair_l k sx sy tx ty pq xu ab).mp code
      exact (f.tm_l Z sx sy tx ty cy fn comm pq xu sw val).unique_l Z ty cy fn
        ((gy.2 b t bt).read_l qy uy code')
    · rcases gy.2 b t bt with ⟨_,_,_,_,code,_⟩ | ⟨_,rfl⟩
      · obtain_dep ⟨p,x,pq,xu,pair⟩ := f.kpair_preimage_l k sx sy tx ty ab code
        exact (bad ⟨p,f.inject.1.input_mem_of_pairMember pq,x,f.inject.1.input_mem_of_pairMember xu,pair⟩).elim
      · exact f.inject.1.1.2 _ _ _ sw ab
  exact eq ▸ sw

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
