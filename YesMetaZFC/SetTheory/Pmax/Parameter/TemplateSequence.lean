import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePacking
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 量词绑定槽的实际移位与遗传大小界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 新实数放在零号槽。其余槽严格按原模板的绑定约定逐个后移。 -/
set_predicate Kq_cons_d / kq_cons_m (B o n m s x t) in M :=
  ⟪Fn0_d(n,B,s) ∧ Fn0_d(m,B,t) ∧ KP.succ0_sat_l(m,n) ∧ x ∈ B ∧ rd_entry0_sat_l(o,x,t) ∧
    ∀ i ∈ n, ∀ j ∈ m, KP.succ0_sat_l(j,i) → ∀ y ∈ B, rd_entry0_sat_l(i,y,s) → rd_entry0_sat_l(j,y,t)⟫

theorem kq_cons_delta_l {d} (B o n m s x t : Term d) : (kq_cons_m B o n m s x t).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (KP.succ0_delta_l ..)
    (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) ?_))))
  exact .forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..) (.forallMem _
    (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

theorem kq_cons_make_l {n : Nat} {v : Fin n → M.Domain} {o a b B s x t : M.Domain}
    (no : Num_d 0 o) (na : Num_d n a) (ab : M.SuccessorOf b a)
    (hs : Wt_seq_d I v s) (ht : Wt_seq_d I (Fin.cases x v) t)
    (vx : ∀ i, M.mem (v i) B) (xb : M.mem x B) : Kq_cons_d B o a b s x t := by
  have nb : Num_d (n+1) b := ⟨a,na,ab⟩
  refine_pack ⟨fn0_of_function_l kp (hs.function_l I kp na vx),
    fn0_of_function_l kp (ht.function_l I kp nb (Fin.cases xb vx)),ab,xb,(ht.entries o x).mpr ⟨0,no,rfl⟩,?_⟩
  intro i _ j _ ij y _ iy
  obtain ⟨l,num,rfl⟩ := (hs.entries i y).mp iy
  exact (ht.entries j (v l)).mpr ⟨l.succ,⟨i,num,ij⟩,rfl⟩

/-- 读取有界移位证书所得的值列与 `Rt_truth_d` 的 `Fin.cases` 完全相同。 -/
theorem kq_cons_read_l {n : Nat} {v : Fin n → M.Domain} {o a b B s x t : M.Domain}
    (no : Num_d 0 o) (na : Num_d n a) (hs : Wt_seq_d I v s) (data : Kq_cons_d B o a b s x t) :
    Wt_seq_d I (Fin.cases x v) t := by
  have nb : Num_d (n+1) b := ⟨a,na,data.2.2.1⟩
  have ft := fn0_function_l kp data.2.1
  obtain_dep ⟨w,wt,_⟩ := wt_seq_decode_l I kp nb ft
  have eq : w = Fin.cases x v := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · exact ft.1.2 o (w 0) x ((wt.entries o (w 0)).mpr ⟨0,no,rfl⟩) data.2.2.2.2.1
    · obtain_dep ⟨i,ni⟩ := num_exists_l kp k.val
      obtain_dep ⟨j,ij⟩ := KP.exists_successor kp i
      have nj : Num_d k.succ.val j := ⟨i,ni,ij⟩
      have iv := (hs.entries i (v k)).mpr ⟨k,ni,rfl⟩
      have jv := data.2.2.2.2.2 i (num_lt_l Z.1 ni na k.isLt) j (num_lt_l Z.1 nj nb k.succ.isLt) ij
        (v k) (data.1.bound_l iv).2 iv
      exact ft.1.2 j (w k.succ) (v k) ((wt.entries j (w k.succ)).mpr ⟨k.succ,nj,rfl⟩) jv
  exact eq ▸ wt

/-- 有界函数图的遗传大小由定义域和值域的实际集合控制。 -/
theorem kq_function_hmem_l {ω θ K A B f : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (hK : H_d I θ K) (aK : M.mem A K) (bK : M.mem B K)
    (fn : M.IsSetFunctionFromTo I f A B) : M.mem f K := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I A B
  apply ZF.h_subsets_l I Z lim hK (ZF.h_product_limit_l Z hw lim wθ hK aK bK prod) f
  intro p pf
  obtain_dep ⟨a,b,ab⟩ := fn.1.1 p pf
  exact (prod p).mpr ⟨a,fn.input_mem_of_pairMember ⟨p,ab,pf⟩,b,fn.output_mem_of_pairMember ⟨p,ab,pf⟩,ab⟩

/-- 目标内部 KP 只做有限配对和有限并，构造实际实参数图。 -/
theorem kq_sequence_mem_l {X c R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {n : Nat} (v : Fin n → M.Domain) (inside : ∀ i, M.mem (v i) X) :
    ∃ s, M.mem s X ∧ Wt_seq_d I v s := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have full := smem_full_l I src tr
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  let w (i : Fin n) : L.Domain := ⟨v i,inside i⟩
  obtain_dep ⟨s,seq⟩ := wt_seq_exists_l (kp_pair_l kX) kX w
  refine ⟨s.val,s.property,?_,fun i x => ⟨?_,?_⟩⟩
  · intro p ps
    obtain ⟨p',hp',rfl⟩ := (full s p).mp ps
    obtain_dep ⟨i,x,code⟩ := seq.pairs p' hp'
    exact ⟨i.val,x.val,image_kpair_l e full code⟩
  · intro ix
    obtain_dep ⟨i',x',edge,rfl,rfl⟩ := image_entry_pull_l kX Z.1 e inj full ix
    obtain ⟨j,jnum,rfl⟩ := (seq.entries i' x').mp edge
    exact ⟨j,image_num_l e inj full kX.1 Z.1 jnum,rfl⟩
  · rintro ⟨j,jnum,rfl⟩
    obtain_dep ⟨i',num⟩ := num_exists_l kX j.val
    have eq := num_unique_l Z.1 (image_num_l e inj full kX.1 Z.1 num) jnum
    exact eq ▸ (image_entry_iff_l e inj full (KP.exists_pair kX) Z.1 i' (w j) s).mp
      ((seq.entries i' (w j)).mpr ⟨j,num,rfl⟩)

end YesMetaZFC.SetTheory.Pmax
