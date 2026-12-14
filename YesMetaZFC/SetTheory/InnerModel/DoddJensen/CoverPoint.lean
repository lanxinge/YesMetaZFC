import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowOmission
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSuccessorRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRepeat

/-! # 在同一编号下识别各张图的值域

取壳时只需保留一次编号本身。编号小于临界点恰好刻画像中的全部对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ ν η δ τ E F H B j A Q U S P e r s q f x y b a : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (l : Extensional M) in
set_predicate Dj_numbered_d / dj_numbered_m (κ e r) in M using l :=
  ⟪∀ x i, rd_entry0_sat_l(x,i,e) → ((∃ y, rd_entry0_sat_l(y,x,r)) ↔ i ∈ κ)⟫

variable (p : M.Models KP) in
set_predicate Dj_numbered_map_d / dj_numbered_map_m (ω δ F e κ E r) in M using p,p.1 :=
  ⟪ω ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(κ) ∧
    (∃ η, Dj_successor_region_d(ω,κ,η,E)) ∧ Dj_embedding_d(ω,E,F,r) ∧
    rd_entry0_sat_l(κ,δ,r) ∧ (∀ i ∈ κ, rd_entry0_sat_l(i,i,r)) ∧ Dj_numbered_d(κ,e,r)⟫

variable (p : M.Models KP) in
set_predicate Dj_point_above_d / dj_point_above_m (ω δ F P e a b) in M using p,p.1 :=
  ⟪∃ κ ∈ b, ∃ c ∈ b, ∃ E r, a ∈ κ ∧ Dj_numbered_map_d(ω,δ,F,e,κ,E,r) ∧
    Dj_support_bound_d(ω,κ,r,P,δ,c)⟫

variable (hw : M.IsOmega ω) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

theoremₛ Dj_lift_d.numbered_l (num : M.IsSetInjectionFromTo I e F δ)
    (fe : Rd_entry_d f e j) (part : Rd_entry_d E F j) (res : M.IsRestrictionOf I r j E) :
    Dj_numbered_d κ e r := by
  have m := g.toLr_map_d
  intro x i xi
  constructor
  · rintro ⟨y,yx⟩
    exact g.index_low_l Z hw ((res.2 y x).mp yx).2 fe num xi
  intro ik
  let φ := Formula.existsMem (.newest : Term 3) (rd_entry0_m .newest (.bound 2) (.bound 3))
  let ρ (a u p : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases u (fun _ => p)),fun _ => a⟩
  have sat a u p : Formula.satisfies (ρ a u p) φ ↔ ∃ y, M.mem y a ∧ Rd_entry_d y u p := by
    simp only [φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (.existsMem _ (rd_entry0_delta_l ..))
    (ρ E i f) (ρ F i e) (Fin.cases part (Fin.cases (g.fixed i ik) (fun _ => fe)))
  obtain_dep ⟨y,ye,yi⟩ := (sat E i f).mp
    (eq.mpr ((sat F i e).mpr ⟨x,num.1.input_mem_of_pairMember xi,xi⟩))
  obtain_dep ⟨z,yz⟩ := m.value_l (m.trans E (m.src_l part) y ye)
  exact ⟨y,(res.2 y x).mpr ⟨ye,num.2 z x i ((m.entry_l Z hw yz (g.fixed i ik) fe).mp yi) xi ▸ yz⟩⟩

theoremₛ Dj_lift_d.closed_l {p} (pf : Rd_entry_d p f j) (fn : Fn0_d δ δ f) (xk : M.mem x κ) :
    ∃ y, M.mem y κ ∧ Rd_entry_d x y f := by
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have low := (map.function_l Z hw m.trans tr src dst g.move g.move pf).mpr fn
  obtain_dep ⟨y,yk,xy⟩ := low.2.1 x xk
  exact ⟨y,yk,(m.entry_l Z hw (g.fixed x xk) (g.fixed y yk) pf).mp xy⟩

namespace Dj_numbered_map_d
variable (left : Dj_numbered_map_d k ω δ F e κ E r)
  (right : Dj_numbered_map_d k ω δ F e ν H s)
  (num : M.IsSetFunctionFromTo I e F δ) (kv : M.mem κ ν)
omit g hw
include left right num kv

/-- 两个初段嵌套，因子图由在共同目标中取同一个值唯一决定。 -/
theoremₛ factor_l :
    ∃ q, Dj_embedding_d k ω E H q ∧ Rd_entry_d κ ν q ∧
      (∀ x, M.mem x κ → Rd_entry_d x x q) ∧ Dj_compatible_d k ν r s q ∧
      ∀ x z, Rd_entry_d x z r → ∃ y, Rd_entry_d x y q ∧ Rd_entry_d y z s := by
  obtain_dep ⟨_,_,_,⟨te,_,c,R,d,W,src,dst,mr⟩,kd,fixed,read⟩ := left
  obtain_dep ⟨_,lim,_,⟨th,_,u,T,_,_,mid,dst',ms⟩,vd,fix',read'⟩ := right
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 dst dst'
  have pre {x z} (xz : Rd_entry_d x z r) : ∃ y, Rd_entry_d y z s := by
    obtain_dep ⟨i,_,zi⟩ := num.2.2 z (mr.1.1.output_mem_of_pairMember xz)
    exact (read' z i zi).mpr (lim.1.transitive κ kv i ((read z i zi).mp ⟨x,xz⟩))
  obtainₛ q,fn,edge := ⟪x ∈ E ↦ y ∈ H | ∃ z, rd_entry0_sat_l(x,z,r) ∧ rd_entry0_sat_l(y,z,s)⟫ using I
  case total =>
    intro x xe
    obtain_dep ⟨z,_,xz⟩ := mr.1.1.2.2 x xe
    exact (pre xz).imp fun _ yz => ⟨z,xz,yz⟩
  case unique =>
    rintro x _ y u ⟨z,xz,yz⟩ ⟨w,xw,uw⟩
    exact ms.1.2 y u w (mr.1.1.1.2 x z w xz xw ▸ yz) uw
  case bound =>
    rintro _ y _ ⟨_,_,yz⟩
    exact ms.1.1.input_mem_of_pairMember yz
  have comm x y z (xy : Rd_entry_d x y q) (yz : Rd_entry_d y z s) : Rd_entry_d x z r := by
    obtain_dep ⟨_,w,xw,yw⟩ := (edge x y).mp xy
    exact ms.1.1.1.2 y w z yw yz ▸ xw
  have via {x y z} (xz : Rd_entry_d x z r) (yz : Rd_entry_d y z s) :=
    (edge x y).mpr ⟨mr.1.1.input_mem_of_pairMember xz,z,xz,yz⟩
  exact ⟨q,⟨te,th,c,R,u,T,src,mid,smap_factor_l I Z mr ms fn comm⟩,via kd vd,
    fun x xk => via (fixed x xk) (fix' x (lim.1.transitive κ kv x xk)),
    fun _ _ xy _ => ((edge _ _).mp xy).2,fun _ _ xz => (pre xz).imp fun _ yz => ⟨via xz yz,yz⟩⟩

omit left right num kv in
/-- 在后一临界点内，记录号码有共同上界。任何高于这个界的前一初段
都会逐项捕获记录。 -/
theoremₛ capture_l {U} (num : M.IsSetFunctionFromTo I e F δ)
    (right : Dj_numbered_map_d k ω δ F e ν H s)
    (wide : Lr_wide_d ω ν) (seq : Fn0_d ω H U) :
    ∃ a, M.mem a ν ∧ ∀ κ E r, Dj_numbered_map_d k ω δ F e κ E r → M.mem a κ → M.mem κ ν →
      ∃ q, Dj_embedding_d k ω E H q ∧ Rd_entry_d κ ν q ∧ (∀ x, M.mem x κ → Rd_entry_d x x q) ∧
        Dj_compatible_d k ν r s q ∧ ∀ i z, Rd_entry_d i z U → ∃ t, Rd_entry_d t z q := by
  have keep := right
  obtain_dep ⟨_,_,_,⟨_,_,_,_,_,_,_,_,ms⟩,_,_,read⟩ := keep
  obtainₛ u,fn,comp := ⟪s ∘ U⟫ via (fn0_function_l k seq),ms.1.1
  obtainₛ g,gn,index := ⟪e ∘ u⟫ via fn,num
  have low : Fn0_d ω ν g := by
    apply (fn0_of_function_l k gn).retarget_l
    intro i j ij
    obtain_dep ⟨_,x,ix,xj⟩ := (index i j).mp ij
    obtain_dep ⟨_,z,_,zx⟩ := (comp i x).mp ix
    exact (read x j xj).mp ⟨z,zx⟩
  obtain_dep ⟨a,av,bound⟩ := wide g low
  refine ⟨a,av,fun κ E r left ak kv => ?_⟩
  obtain_dep ⟨q,h,move,fix,rel,via'⟩ := left.factor_l Z right num kv
  refine ⟨q,h,move,fix,rel,fun i z iz => ?_⟩
  obtain_dep ⟨x,xf,zx⟩ := ms.1.1.2.2 z (seq.bound_l iz).2
  obtain_dep ⟨j,_,xj⟩ := num.2.2 x xf
  have iw := (seq.bound_l iz).1
  have ja := bound i j ((index i j).mpr ⟨iw,x,(comp i x).mpr ⟨iw,z,iz,zx⟩,xj⟩)
  obtain_dep ⟨_,lim,_,_,_,_,early⟩ := left
  obtain_dep ⟨y,yx⟩ := (early x j xj).mpr (lim.1.transitive a ak j ja)
  obtain_dep ⟨t,yt,tx⟩ := via' y x yx
  exact ⟨y,ms.1.2 t z x tx zx ▸ yt⟩

end Dj_numbered_map_d

end YesMetaZFC.SetTheory.InnerModel
