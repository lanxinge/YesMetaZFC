import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullStep
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverDescentRank

/-! # 初等壳的传递编码及其逆图都在 K 中

内部载体用整个壳在 Mostowski 递归中的值表示。指定成员的号码则是
同一递归对该成员的值，因此可以直接收集可数个号码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y V d S U N j f a b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "L" => ZF.models_kpi_l Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

theoremₛ Dj_core_d.collapse_l (cx : Dj_core_d k ω X) (tr : M.TransitiveSet U)
    (iso : Mc_iso_d X U f) : Dj_core_d k ω U ∧ Dj_core_d k ω f := by
  obtain_dep ⟨r,A,h,T,tc,build⟩ := cx
  obtain ⟨cu,cf⟩ := Relative.la_mostowski_l Z tc.1 build tr iso
  exact ⟨⟨r,A,h,T,tc,cu⟩,⟨r,A,h,T,tc,cf⟩⟩

theoremₛ Dj_core_d.reverse_l {g} (cx : Dj_core_d k ω X) (cu : Dj_core_d k ω U)
    (cf : Dj_core_d k ω f) (gn : Fn0_d U X g)
    (rev : ∀ x y, Rd_entry_d y x g ↔ Rd_entry_d x y f) (hw : M.IsOmega ω) :
    Dj_core_d k ω g := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat y x : φ.denote ρ y x ↔ Rd_entry_d x y f := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨G,cg,read⟩ := cu.relation_l Z hw cx φ ρ (fun _ => cf)
  have eq : G = g := by
    apply Z.1.eq_of_same_members
    intro p
    rw [read]
    constructor
    · rintro ⟨y,_,x,_,pair,test⟩
      obtain_dep ⟨q,tag,qg⟩ := (rev x y).mpr ((sat y x).mp test)
      exact I.unique tag pair ▸ qg
    · intro pg
      obtain_dep ⟨y,yu,x,xx,pair⟩ := gn.1 p pg
      exact ⟨y,yu,x,xx,pair,(sat y x).mpr ((rev x y).mp ⟨p,pair,pg⟩)⟩
  exact eq ▸ cg

structure Dj_hull_code_d (p : M.Models KP) (ω X V d U f j : M.Domain) : Prop where
  trans : M.TransitiveSet U
  collapse : Mc_iso_d X U f
  inverse : M.IsSetBijectionFromTo (kp_pair_l p) j U X
  read : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y f
  elementary : ∃ c R, Smem_d (kp_pair_l p) c U R ∧ Smap_d (kp_pair_l p) ω c d U V j
  carrier : Dj_core_d p ω U
  forward : Dj_core_d p ω f
  backward : Dj_core_d p ω j

namespace Dj_hull_code_d
variable (h : Dj_hull_code_d k ω X V d U f j)
include h

theoremₛ entry_l : Rd_entry_d b a j ↔ M.mem a X ∧ Mc_value_d X a b := by
  rw [h.read]
  constructor
  · intro ab
    exact ⟨(h.collapse.function.bound_l ab).1,h.collapse.toMc_map_d.canonical_l L h.trans ab⟩
  · rintro ⟨ax,ab⟩
    obtain_dep ⟨v,_,av⟩ := h.collapse.function.2.1 a ax
    exact mc_value_unique_l L (h.collapse.toMc_map_d.canonical_l L h.trans av) ab ▸ av

theoremₛ carrier_l : Mc_value_d X X U := by
  obtain_dep ⟨T,t⟩ := mc_value_exists_l L X X
  have eq : T = U := by
    apply Z.1.eq_of_same_members
    intro u
    rw [mc_value_equation_l L t]
    constructor
    · rintro ⟨x,xx,_,xu⟩
      exact h.inverse.1.1.input_mem_of_pairMember ((h.entry_l Z).mpr ⟨xx,xu⟩)
    · intro uu
      obtain_dep ⟨x,xx,ux⟩ := h.inverse.1.1.2.2 u uu
      exact ⟨x,xx,(h.entry_l Z).mp ux⟩
  exact eq ▸ t

end Dj_hull_code_d

include hw in
theoremₛ Dj_inner_hull_d.code_l (tv : M.TransitiveSet V) (m : Smem_d I d V S)
    (h : Dj_inner_hull_d k ω κ d V S X) :
    ∃ U f j, Dj_hull_code_d k ω X V d U f j := by
  obtain_dep ⟨sm,_,_,sub,elem⟩ := h
  obtain_dep ⟨U,f,j,c,R,tr,iso,bij,inv,src,map⟩ := selem_collapse_l Z hw tv m sub elem
  obtain ⟨cu,cf⟩ := sm.1.collapse_l Z tr iso
  exact ⟨U,f,j,tr,iso,bij,inv,⟨c,R,src,map⟩,cu,cf,
    sm.1.reverse_l Z cu cf (fn0_of_function_l k bij.1.1) inv hw⟩

end YesMetaZFC.SetTheory.InnerModel
