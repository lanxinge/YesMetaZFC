import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredOperations

/-! # 有限参数的程序截面

f(x) 由 F(⟨p,x⟩) 给出。参数不进入无参数运算表 P，
两个程序并用时将它们的参数重新配对。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n m F G p x y z : M.Domain}

def Ra_calc_d (W P n : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  ∃ F, Rd_entry_d n F P ∧ ∃ p, M.mem p W ∧ ∀ x, M.mem x W → Ra_section_d W F p x (f x)

def Ra_dec_d (W P n : M.Domain) (D : M.Domain → Prop) : Prop :=
  ∃ F, Rd_entry_d n F P ∧ ∃ p, M.mem p W ∧ ∀ x, M.mem x W → (Ra_pos_d W F p x ↔ D x)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P)
  {f g : M.Domain → M.Domain} {D E : M.Domain → Prop}
include t

theoremₛ Ra_calc_d.into_l (h : Ra_calc_d W P n f) (xw : M.mem x W) : M.mem (f x) W := by
  haveₛ⟨_,nf,_,_,row⟩ := h
  haveₛ⟨_,_,_,e⟩ := row x xw
  exact ((t.bound_l Z nf).bound_l e).2

theoremₛ Ra_measured_m.var_l (nw : M.mem n ω) : Ra_calc_d W P n (fun x => x) := by
  haveₛ⟨R,nr,right⟩ := t.coord_l Z nw false
  refine ⟨R,nr,ω,t.index,fun x xw => ?_⟩
  haveₛ⟨q,qw,pair⟩ := (t.base_l Z).closed.pair_l k t.index xw
  exact ⟨q,qw,pair,right.value_l qw pair⟩

theoremₛ Ra_measured_m.constant_l (nw) (pw : M.mem p W) :
    Ra_calc_d W P n (fun _ => p) := by
  haveₛ⟨L,nl,left⟩ := t.coord_l Z nw true
  refine ⟨L,nl,p,pw,fun x xw => ?_⟩
  haveₛ⟨q,qw,pair⟩ := (t.base_l Z).closed.pair_l k pw xw
  exact ⟨q,qw,pair,left.value_l qw pair⟩

/-- 把原来的参数放进新参数的指定坐标，输入变量不变。 -/
theoremₛ Ra_measured_m.pad_l (nf : Rd_entry_d n F P) (left : Bool) :
    ∃ G, Rd_entry_d n G P ∧ ∀ ⦃a b p x y⦄, M.mem p W → M.mem x W → KPair_d M p a b →
      Ra_section_d W F (if left then a else b) x y → Ra_section_d W G p x y := by
  have nw := (t.ops.bound_l nf).1
  haveₛ⟨l,nl,first⟩ := t.coord_l Z nw true
  haveₛ⟨r,nr,last⟩ := t.coord_l Z nw false
  haveₛ⟨s,ns,proj⟩ := t.coord_l Z nw left
  haveₛ⟨i,ni,ls⟩ := t.comp_l Z nl ns
  haveₛ⟨j,nj,ir⟩ := t.zip_l Z ni nr
  haveₛ⟨G,ng,apply⟩ := t.comp_l Z nj nf
  refine ⟨G,ng,?_⟩
  rintro a b p x y pw xw pair ⟨_,_,tag,edge⟩
  haveₛ⟨w,ww,px⟩ := (t.base_l Z).closed.pair_l k pw xw
  exact ⟨w,ww,px,apply (ir (ls (first.value_l ww px) (proj.value_l pw pair))
    (last.value_l ww px) tag) edge⟩

namespace Ra_calc_d
variable (h : Ra_calc_d W P n f)
include h

theoremₛ pair_l (j : Ra_calc_d W P n g) :
    ∃ v : M.Domain → M.Domain, Ra_calc_d W P n v ∧ ∀ x, KPair_d M (v x) (f x) (g x) := by
  haveₛ⟨v,tag⟩ := Classical.axiomOfChoice fun x => I.total (f x) (g x)
  haveₛ⟨_,nu,a,aw,fa⟩ := h
  haveₛ⟨_,nv,b,bw,gb⟩ := j
  haveₛ⟨p,pw,ab⟩ := (t.base_l Z).closed.pair_l k aw bw
  haveₛ⟨F,nf,left⟩ := t.pad_l Z nu true
  haveₛ⟨G,ng,right⟩ := t.pad_l Z nv false
  haveₛ⟨H,nh,zip⟩ := t.zip_l Z nf ng
  refine ⟨v,⟨H,nh,p,pw,fun x xw => ?_⟩,tag⟩
  haveₛ⟨u,uw,px,uf⟩ := left pw xw ab (fa x xw)
  haveₛ⟨_,_,px',ug⟩ := right pw xw ab (gb x xw)
  exact ⟨u,uw,px,zip uf (I.unique px' px ▸ ug) (tag x)⟩

theoremₛ apply_l (nf)
    (run : ∀ x, M.mem x W → Rd_entry_d (f x) (g x) F) : Ra_calc_d W P n g := by
  haveₛ⟨_,ng,p,pw,read⟩ := h
  haveₛ⟨H,nh,comp⟩ := t.comp_l Z ng nf
  refine ⟨H,nh,p,pw,fun x xw => ?_⟩
  haveₛ⟨w,ww,tag,val⟩ := read x xw
  exact ⟨w,ww,tag,comp val (run x xw)⟩

theoremₛ map_l (nf) :
    ∃ v : M.Domain → M.Domain, Ra_calc_d W P n v ∧
      ∀ x, M.mem x W → Rd_entry_d (f x) (v x) F := by
  haveₛ⟨u,read⟩ := rj_eval_l (t.bound_l Z nf)
  have rows x xw := read (f x) (h.into_l Z t xw)
  exact ⟨fun x => u (f x),h.apply_l Z t nf (g := fun x => u (f x)) rows,rows⟩

theoremₛ comp_l (j) : Ra_calc_d W P n (fun x => g (f x)) := by
  haveₛ⟨F,nf,p,pw,read⟩ := j
  haveₛ⟨v,hv,tag⟩ := (t.constant_l Z (t.ops.bound_l nf).1 pw).pair_l Z t h
  refine hv.apply_l Z t nf ?_
  intro x xw
  haveₛ⟨_,_,pair,edge⟩ := read _ (h.into_l Z t xw)
  exact I.unique pair (tag x) ▸ edge

theoremₛ test_l : Ra_dec_d W P n (fun x => ∃ y, M.mem y (f x)) := by
  haveₛ⟨F,nf,p,pw,row⟩ := h
  refine ⟨F,nf,p,pw,fun x xw => ?_⟩
  haveₛ⟨_,_,pair,edge⟩ := row x xw
  exact Ra_pos_d.read_l (t.base_l Z).trans (fn0_function_l k (t.bound_l Z nf)) pair edge

end Ra_calc_d

theoremₛ Ra_measured_m.split_l (nw) :
    ∃ l r : M.Domain → M.Domain, Ra_calc_d W P n l ∧ Ra_calc_d W P n r ∧
      ∀ p x y, M.mem p W → KPair_d M p x y → l p = x ∧ r p = y := by
  haveₛ⟨F,nf,left⟩ := t.coord_l Z nw true
  haveₛ⟨G,ng,right⟩ := t.coord_l Z nw false
  haveₛ⟨l,hl,vl⟩ := (t.var_l Z nw).map_l Z t nf
  haveₛ⟨r,hr,vr⟩ := (t.var_l Z nw).map_l Z t ng
  exact ⟨l,r,hl,hr,fun p _ _ pw pair =>
    ⟨(fn0_function_l k left.1).1.2 p _ _ (vl p pw) (left.value_l pw pair),
     (fn0_function_l k right.1).1.2 p _ _ (vr p pw) (right.value_l pw pair)⟩⟩

end YesMetaZFC.SetTheory.InnerModel
