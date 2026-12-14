import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCode

/-! # 可数壳链的传递坍塌与相邻过渡图

相邻壳的包含给出传递载体间的函数。载体和函数都在 K 的同一个遗传片段内，
过渡函数的值只由两次 Mostowski 递归决定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y U T f g i j N a Z₀ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw

variable (p : M.Models KP) in
set_predicate Dj_hull_incl_d / dj_hull_incl_m (X Y f) in M using p.1,(kp_pair_l p) :=
  ⟪Formula.satisfies_isRelation_iff(f) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) ↔ ∃ z ∈ X, mc_value_sat_l(X,z,x) ∧ mc_value_sat_l(Y,z,y)⟫

omit hw in
theoremₛ Dj_hull_incl_d.unique_l {p : M.Models KP}
    (h : Dj_hull_incl_d p X Y f) (h' : Dj_hull_incl_d p X Y g) : f = g :=
  Structure.IsSetRelation.eq_of_pairMember_iff p.1 (𝕀 := kp_pair_l p) h.1 h'.1
    (fun x y => (h.2 x y).trans (h'.2 x y).symm)

variable {v t H : D.Domain} {V d : M.Domain}
  (reg : D.IsRegularCardinal J t) (vt : D.mem v t) (wt : M.mem ω t.val) (hh : H_d J t H)
  (h : Dj_hull_code_d k ω X V d U f i) (sm : Dj_small_d k ω v.val X)
include reg vt hh h sm

theoremₛ Dj_hull_code_d.mem_l : M.mem U H.val := by
  let u : D.Domain := ⟨U,h.carrier⟩
  have tr : D.TransitiveSet u := fun x hx y hy => h.trans x.val hx y.val hy
  obtain_dep ⟨cx,p,cp,inj⟩ := sm
  obtain_dep ⟨q,cq,comp⟩ := h.carrier.comp_l Z hw cx v.property h.backward cp
    (fn0_of_function_l k h.inverse.1.1) (fn0_of_function_l k inj.1)
  have low : Dj_small_d k ω v.val U := by
    refine ⟨h.carrier,q,cq,fn0_function_l k comp.1,fun x y z xz yz => ?_⟩
    have val {x y} := comp.entry_l (x := x) (z := y) (fn0_of_function_l k h.inverse.1.1) (fn0_of_function_l k inj.1)
    obtain_dep ⟨a,xa,az⟩ := val.mp xz
    obtain_dep ⟨b,yb,bz⟩ := val.mp yz
    exact h.inverse.1.2 x y b (inj.2 a b z az bz ▸ xa) yb
  exact (hh u).mpr (ZF.hmem_of_subset_l J W reg.isLimitOrdinal tr (fun _ h => h) vt
    (dj_small_core_l Z hw (d := v) (a := u) low))

include wt in
theoremₛ Dj_hull_code_d.inclusion_l (h' : Dj_hull_code_d k ω Y V d T g j)
    (sn : Dj_small_d k ω v.val Y) (sub : M.MemberSubset X Y) :
    ∃ r, M.mem r H.val ∧ Dj_hull_incl_d k X Y r ∧ Fn0_d U T r := by
  have xi := (fn0_of_function_l k h.inverse.1.1).mono_target_l sub
  obtain_dep ⟨r,cr,comp⟩ := h.carrier.comp_l Z hw sn.1 h'.carrier h.backward h'.forward xi h'.collapse.function
  have uh := h.mem_l C hw reg vt hh sm
  have th := h'.mem_l C hw reg vt hh sn
  have fn := dj_function_read_l Z hw (a := ⟨U,h.carrier⟩) (b := ⟨T,h'.carrier⟩) (h := ⟨r,cr⟩) comp.1
  have rh := ZFC.h_function_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) reg wt hh (D := ⟨U,h.carrier⟩) uh
    (fn.mono_target_l J (ZF.h_transitive_l J W hh ⟨T,h'.carrier⟩ th))
  refine ⟨r,rh,⟨(fn0_function_l k comp.1).1.1,fun x y => ?_⟩,comp.1⟩
  rw [comp.entry_l xi h'.collapse.function]
  constructor
  · rintro ⟨z,xz,zy⟩
    obtain ⟨zx,hx⟩ := (h.entry_l Z).mp xz
    exact ⟨z,zx,hx,((h'.entry_l Z).mp ((h'.read z y).mpr zy)).2⟩
  · rintro ⟨z,zx,hx,hy⟩
    exact ⟨z,(h.entry_l Z).mpr ⟨zx,hx⟩,(h'.read z y).mp ((h'.entry_l Z).mpr ⟨sub z zx,hy⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
