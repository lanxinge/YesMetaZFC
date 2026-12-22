import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemLocalMap

/-! # 有限项求值沿初等图交换

只在源层作项归纳。目标可能有不在像中的新记录，因而逐指令重建求值，
不直接搬运整张求值表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A c R Y B d S j G H U p q x u y v : M.Domain}

namespace Spred_s0map_d
section
variable (k : M.Models KP) (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
  (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

theoremₛ sop_l (n : Nat) (pq : Rd_entry_d p q j) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) :
    Sop_d (kp_pair_l k) n p x y ↔ Sop_d (kp_pair_l k) n q u v := by transferₛ via f

theoremₛ tm_var_l (pq : Rd_entry_d p q j) (h : Ra_tm_var_d k X p) : Ra_tm_var_d k Y q := by
  rintro ⟨a,_,b,_,head⟩
  obtain_dep ⟨n, hn, t, z, nz, ab, zt⟩ := head.op_l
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
  (fn : M.IsSetFunctionFromTo I H Y Y)
include sx sy f tx ty cy fn

section
variable (cu : Rd_closed_d U) (keep : ∀ t, M.mem t U → ∀ z, Rd_entry_d t z H → M.mem z U)
  (comm : Ra_link_d j U G H)
include cu keep comm

/-- 在闭集 U 上作项归纳，同时记录求值结果仍在 U。复合项的第二个实参由此得到。 -/
theoremₛ tm_on_l (pq : Rd_entry_d p q j) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j)
    (qu : M.mem q U) (uu : M.mem u U) (val : Ra_tm_d k X G p x y) :
    Ra_tm_d k Y H q u v ∧ M.mem v U := by
  have out {s t} (st : Rd_entry_d s t j) := f.inject.1.output_mem_of_pairMember st
  apply ra_tm_induction_l Z tx (fun a => ∀ b s t z w,
    Rd_entry_d a b j → Rd_entry_d s t j → Rd_entry_d z w j → M.mem b U → M.mem t U →
    Ra_tm_d k X G a s z → Ra_tm_d k Y H b t w ∧ M.mem w U) ?_ ?_ ?_
    p (f.inject.1.input_mem_of_pairMember pq) q x u y v pq xu yv qu uu val
  · obtainₛ D,read := ⟪a ∈ X | ∀ b s t z w, rd_entry0_sat_l(a,b,j) → rd_entry0_sat_l(s,t,j) →
      rd_entry0_sat_l(z,w,j) → b ∈ U → t ∈ U → Ra_tm_d(X,G,a,s,z) → Ra_tm_d(Y,H,b,t,w) ∧ w ∈ U⟫
    exact ⟨D,read⟩
  · intro a _ var b s t z w ab st zw _ tu h
    have eq := h.var_l tx var
    subst z
    obtain rfl := f.inject.1.1.2 s t w st zw
    exact ⟨ra_tm_var_l cy (out ab) (out st) (f.tm_var_l k sx sy tx ty ab var),tu⟩
  intro r a b _ ax bx ha hb n hn op r' s t z w rr st zw ru tu h
  obtain_dep ⟨a',_,aa⟩ := f.inject.1.2.2 a ax
  obtain_dep ⟨b',_,bb⟩ := f.inject.1.2.2 b bx
  have op' := (f.sop_l k sx sy tx ty n rr aa bb).mp op
  have args : M.mem a' U ∧ M.mem b' U := by
    obtain_dep ⟨_,_,_,tag,head⟩ := op'
    exact cu.unpair_l k (cu.unpair_l k ru head).2 tag
  have build := ra_tm_build_l ty cy (out rr) (out st) (out zw) op' (G := H)
  have body := h.read_l tx hn op
  match n with
  | 0 =>
    have eq : z = a := body
    subst z
    have e := f.inject.1.1.2 a w a' zw aa
    exact ⟨build e,e.symm ▸ args.1⟩
  | 1 =>
    obtain_dep ⟨l,r,hl,hr,pair⟩ := body
    obtain_dep ⟨l',_,ll⟩ := f.inject.1.2.2 l (hl.mem_l tx).2.2
    obtain_dep ⟨r',_,rl⟩ := f.inject.1.2.2 r (hr.mem_l tx).2.2
    obtain ⟨vl,lu⟩ := ha _ _ _ _ _ aa st ll args.1 tu hl
    obtain ⟨vr,ru⟩ := hb _ _ _ _ _ bb st rl args.2 tu hr
    have tag := (f.kpair_l k sx sy tx ty ll rl zw).mp pair
    exact ⟨build ⟨l',r',vl,vr,tag⟩,cu .opair l' r' l' lu ru lu w (rd_opair_value_l Z.1 tag)⟩
  | 2 =>
    obtain_dep ⟨l,hl,hr⟩ := body
    obtain_dep ⟨l',_,ll⟩ := f.inject.1.2.2 l (hl.mem_l tx).2.2
    obtain ⟨vl,lu⟩ := ha _ _ _ _ _ aa st ll args.1 tu hl
    obtain ⟨vr,wu⟩ := hb _ _ _ _ _ bb ll zw args.2 lu hr
    exact ⟨build ⟨l',vl,vr⟩,wu⟩
  | 3 =>
    obtain_dep ⟨w',_,tw⟩ := fn.2.2 t (out st)
    have eq := f.inject.1.1.2 z w w' zw (comm s t z w' st tu body tw)
    exact ⟨build (eq.symm ▸ tw),eq.symm ▸ keep t tu w' tw⟩
  | 4 =>
    have val := (f.rud_l I k sx sy tx ty .union st st st zw).mp body
    exact ⟨build val,cu .union t t t tu tu tu w val⟩
  | _ + 5 => omega

/-- 两端统一求值图的交换性，包括非序对输入。 -/
theoremₛ tm_graph_on_l {P Q} (gx : Ra_tm_graph_d k X G P) (gy : Ra_tm_graph_d k Y H Q) : Ra_link_d j U P Q := by
  intro a b s t ab bu as' bt
  obtain_dep ⟨w,_,sw⟩ := f.inject.1.2.2 s (gx.1.output_mem_of_pairMember as')
  have eq : w = t := by
    rcases gx.2 a s as' with ⟨p,px,x,xx,code,val⟩ | ⟨bad,rfl⟩
    · obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p px
      obtain_dep ⟨u,uy,xu⟩ := f.inject.1.2.2 x xx
      have code' := (f.kpair_l k sx sy tx ty pq xu ab).mp code
      obtain ⟨qu,uu⟩ := cu.unpair_l k bu code'
      exact (f.tm_on_l Z sx sy tx ty cy fn cu keep comm pq xu sw qu uu val).1.unique_l Z ty cy fn
        ((gy.2 b t bt).read_l qy uy code')
    · rcases gy.2 b t bt with ⟨_,_,_,_,code,_⟩ | ⟨_,rfl⟩
      · obtain_dep ⟨p,x,pq,xu,pair⟩ := f.kpair_preimage_l k sx sy tx ty ab code
        exact (bad ⟨p,f.inject.1.input_mem_of_pairMember pq,x,f.inject.1.input_mem_of_pairMember xu,pair⟩).elim
      · exact f.inject.1.1.2 _ _ _ sw ab
  exact eq ▸ sw

end

theoremₛ tm_graph_l (comm : Ra_comm_d j G H) {P Q}
    (gx : Ra_tm_graph_d k X G P) (gy : Ra_tm_graph_d k Y H Q) : Ra_comm_d j P Q :=
  (f.tm_graph_on_l Z sx sy tx ty cy fn cy (fun _ _ _ v => fn.output_mem_of_pairMember v)
    comm.link_l gx gy).full_l (fun _ _ xy => f.inject.1.output_mem_of_pairMember xy)

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
