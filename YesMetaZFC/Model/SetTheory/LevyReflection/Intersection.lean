import YesMetaZFC.Model.SetTheory.LevyReflection.Absorb
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 两条闭包链的精确交集

若第二个壳逐点包含其小成员，则它在 μ 上的迹为真初段 ξ。
第一条链的每个阶段都小，故第二个壳与并壳的交恰为前 ξ 个阶段的并。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ R L H A σ B p P u j : M.Domain} {Φ Ψ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只记录计算交集所用的链数据。 -/
structure Lr_chain_d (l : M.Models KP) (ω μ R L H : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (kp_pair_l l) R μ
  ran : M.IsRangeOf (kp_pair_l l) L R
  seen : ∀ x, M.mem x H ↔ Fc_seen_d (kp_pair_l l) R x
  small : ∀ ⦃i Y⦄, Rd_entry_d i Y R → Fc_below_d (kp_pair_l l) ω μ Y

set_predicate Lr_prefix_d / lr_prefix_m (R i P) in M :=
  ⟪∀ x, x ∈ P ↔ ∃ j ∈ i, ∃ Y, rd_entry0_sat_l(j,Y,R) ∧ x ∈ Y⟫

private set_predicate Lr_enter0_d / lr_enter0_m (μ L R x) in M :=
  ⟪∃ i ∈ μ, ∃ Y ∈ L, rd_entry0_sat_l(i,Y,R) ∧ x ∈ Y⟫

private theoremₛ lr_enter0_delta_l {n} (μ L R x : Term n) : (lr_enter0_m μ L R x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))

namespace Lr_map_d
variable (hw : M.IsOmega ω) (m : Lr_map_d k ω A σ Φ)
  (wm : M.mem ω μ) (cm : M.IsCardinal I μ) (small : Fc_below_d I ω μ A)
  (all : ∀ {a b}, Rd_entry_d a b σ → Fc_below_d I ω μ b → ∀ y, M.mem y b → ∃ x, Rd_entry_d x y σ)
include hw m wm cm small all

/-- 第二壳在 μ 上的迹是一个真正小于 μ 的序数。 -/
theoremₛ initial_l : ∃ ξ, M.mem ξ μ ∧ ∀ i, M.mem i ξ ↔ M.mem i μ ∧ ∃ b, Rd_entry_d b i σ := by
  obtainₛ ξ,cut := ⟪i ∈ μ | ∃ b, rd_entry0_sat_l(b,i,σ)⟫
  have tr : M.TransitiveSet ξ := by
    intro i ix y yi
    obtain_dep ⟨im,b,bi⟩ := (cut i).mp ix
    have low := fc_below_l I Z cm.1 wm im
      (ZF.exists_inclusionInjection Z I (source := i) (fun _ h => h))
    exact (cut y).mpr ⟨cm.1.transitive i im y yi,all bi low y yi⟩
  have ox := KP.ordinal_of_transitive_l k tr (fun i ix => cm.1.mem ((cut i).mp ix).1)
  have sub := (m.fixed_l Z hw tr (fun i ix => ((cut i).mp ix).2)).1
  have proper (le : M.MemberSubset μ ξ) : False := by
    obtain_dep ⟨ν,vm,_,f,inj⟩ := small
    obtainₛ _,inc := ⟪μ ↪ A⟫ using I via (show M.MemberSubset μ A from fun x hx => sub x (le x hx))
    exact ZF.cardinal_not_le_member_l I Z cm vm (ZF.exists_compositionInjection Z I inc inj)
  refine ⟨ξ,?_,cut⟩
  rcases KP.ordinal_trichotomy_l k ox cm.1 with eq | lt | gt
  · exact (proper (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (proper (ox.transitive μ gt)).elim

/-- 第一条链与第二壳的交恰为一个前缀。进入阶段由有界公式反射，
反向包含则用第二壳对小集合的逐点封闭性。 -/
theoremₛ intersection_l {μ' R' L'} (chain : Lr_chain_d k ω μ R L H)
    (mm : Rd_entry_d μ' μ σ) (rr : Rd_entry_d R' R σ) (ll : Rd_entry_d L' L σ) :
    ∃ ξ P, M.mem ξ μ ∧ Lr_prefix_d R ξ P ∧
      ∀ y, M.mem y P ↔ M.mem y H ∧ ∃ x, Rd_entry_d x y σ := by
  obtain_dep ⟨ξ,xm,low⟩ := m.initial_l Z hw wm cm small @all
  obtainₛ P,cut := ⟪y ∈ H | ∃ x, rd_entry0_sat_l(x,y,σ)⟫
  have rf : M.IsSetFunctionFromTo I R μ L := ⟨chain.seq.2.1,chain.seq.2.2,fun i im =>
    ((chain.seq.2.2 i).mp im).imp fun Y iy => ⟨(chain.ran Y).mpr ⟨i,iy⟩,iy⟩⟩
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := m.delta_l Z hw φ c d
  have fn := fn0_of_function_l k rf
  have fn' : Fn0_d μ' L' R' := by transferₛ from fn via delta using [mm,ll,rr] reading fn0_sat_l
  refine ⟨ξ,P,xm,fun y => (cut y).trans ⟨?_,?_⟩,cut⟩
  · rintro ⟨yh,x,xy⟩
    obtain_dep ⟨i,Y,iy,mem⟩ := (chain.seen y).mp yh
    have ent : Lr_enter0_d μ L R y :=
      ⟨i,rf.input_mem_of_pairMember iy,Y,rf.output_mem_of_pairMember iy,iy,mem⟩
    have pull : Lr_enter0_d μ' L' R' x := by
      transferₛ from ent via delta using [mm,ll,rr,xy,lr_enter0_delta_l]
    obtain_dep ⟨a,am,U,ul,au,xu⟩ := pull
    obtain_dep ⟨b,ab⟩ := m.value_l (m.trans μ' (m.src_l mm) a am)
    obtain_dep ⟨V,uv⟩ := m.value_l (m.trans L' (m.src_l ll) U ul)
    exact ⟨b,(low b).mpr ⟨(m.mem_l Z hw ab mm).mp am,a,ab⟩,V,
      (m.entry_l Z hw ab uv rr).mp au,(m.mem_l Z hw xy uv).mp xu⟩
  · rintro ⟨i,ix,Y,iy,yY⟩
    obtain_dep ⟨im,a,ai⟩ := (low i).mp ix
    obtain_dep ⟨U,ul,au⟩ := fn'.2.1 a ((m.mem_l Z hw ai mm).mpr im)
    obtain_dep ⟨V,uv⟩ := m.value_l (m.trans L' (m.src_l ll) U ul)
    obtain rfl := rf.1.2 i V Y ((m.entry_l Z hw ai uv rr).mp au) iy
    exact ⟨(chain.seen y).mpr ⟨i,_,iy,yY⟩,all uv (chain.small iy) y yY⟩

end Lr_map_d

variable (l : M.Models KP) in
/-- j 把传递集合 A 保隶属地双射到壳 P。 -/
set_predicate Lr_inverse_d / lr_inverse_m (P A j) in M using l.1,(kp_pair_l l) :=
  ⟪Formula.satisfies_isTransitive_iff(A) ∧ Formula.satisfies_isInjectionFromTo_iff(j,A,P) ∧
    (∀ y ∈ P, ∃ x ∈ A, rd_entry0_sat_l(x,y,j)) ∧
    ∀ x y a b, rd_entry0_sat_l(x,a,j) → rd_entry0_sat_l(y,b,j) → (x ∈ y ↔ a ∈ b)⟫

theoremₛ Lr_inverse_d.unique_l {A' j'} (h : Lr_inverse_d k P A j)
    (g : Lr_inverse_d k P A' j') : A = A' ∧ j = j' := by
  have back {D q} (s : Lr_inverse_d k P D q) :
      ∃ F, Mc_map_d P D F ∧ ∀ a b, Rd_entry_d a b F ↔ Rd_entry_d b a q := by
    have bij : M.IsSetBijectionFromTo I q D P := ⟨s.2.1,s.2.2.1⟩
    obtainₛ F,fn,inv := ⟪invₛ(q)⟫ via bij
    exact ⟨F,⟨fn0_of_function_l k fn.1.1,fun x hx => (fn.2 x hx).imp fun _ h => h.2,
      fun a b x y ax by' => (s.2.2.2 x y a b ((inv _ _).mp ax) ((inv _ _).mp by')).symm⟩,inv⟩
  obtain_dep ⟨F,hf,rev⟩ := back h
  obtain_dep ⟨G,hg,rev'⟩ := back g
  obtain ⟨eq,rfl⟩ := mc_map_unique_l K hf hg h.1 g.1
  exact ⟨eq,h.2.1.1.1.1.eq_of_pairMember_iff Z.1 g.2.1.1.1.1 fun x y =>
    (rev y x).symm.trans (rev' y x)⟩

private set_predicate Lr_onto0_d / lr_onto0_m (B p y) in M :=
  ⟪∃ z ∈ B, rd_entry0_sat_l(z,y,p)⟫

private theoremₛ lr_onto0_delta_l {n} (B p y : Term n) : (lr_onto0_m B p y).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

/-- 式 (2) 的箭头。若 σ(u)=B，则 p ∘ σ 在 u 上的值域恰为两个壳的交。
对 B 只用其作为对象在 σ 的像中，绝不要求 σ 的像包含 B 的全部成员。 -/
theoremₛ Lr_map_d.factor_l {H' p'} (hw : M.IsOmega ω)
    (m : Lr_map_d k ω A σ Φ) (top : Lr_map_d k ω B p Ψ)
    (bij : M.IsSetBijectionFromTo I p B H) (ub : Rd_entry_d u B σ)
    (hh : Rd_entry_d H' H σ) (pp : Rd_entry_d p' p σ)
    (part : ∀ y, M.mem y P ↔ M.mem y H ∧ ∃ x, Rd_entry_d x y σ) :
    ∃ j, Lr_inverse_d k P u j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x u ∧ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d z y p := by
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := m.delta_l Z hw φ c d
  have tu : M.TransitiveSet u := by transferₛ from top.trans via delta using [ub] reading Formula.satisfies_isTransitive_iff
  have fn := fn0_of_function_l k bij.1.1
  have src : Fn0_d u H' p' := by transferₛ from fn via delta using [ub,hh,pp] reading fn0_sat_l
  obtainₛ (point) j,map,read := ⟪x ∈ u ↦ y ∈ P | ∃ z, rd_entry0_sat_l(x,z,σ) ∧ rd_entry0_sat_l(z,y,p)⟫ using I
  case value =>
    intro x xu
    obtain_dep ⟨z,xz⟩ := m.value_l (m.trans u (m.src_l ub) x xu)
    obtain_dep ⟨t,th,xt⟩ := src.2.1 x xu
    obtain_dep ⟨y,ty⟩ := m.value_l (m.trans H' (m.src_l hh) t th)
    have zy := (m.entry_l Z hw xz ty pp).mp xt
    refine ⟨y,(part y).mpr ⟨(fn.bound_l zy).2,t,ty⟩,⟨z,xz,zy⟩,?_⟩
    rintro b ⟨a,xa,ab⟩
    exact top.unique_l (m.unique_l xz xa ▸ zy) ab
  refine ⟨j,⟨tu,⟨map,?_⟩,?_,?_⟩,read⟩
  · intro x y z xz yz
    obtain_dep ⟨_,a,xa,az⟩ := (read _ _).mp xz
    obtain_dep ⟨_,b,yb,bz⟩ := (read _ _).mp yz
    exact m.inj_l (top.inj_l az bz ▸ xa) yb
  · intro y yp
    obtain_dep ⟨yh,t,ty⟩ := (part y).mp yp
    have hit : Lr_onto0_d B p y := bij.2 y yh
    have back : Lr_onto0_d u p' t := by
      transferₛ from hit via delta using [ub,pp,ty,lr_onto0_delta_l]
    obtain_dep ⟨x,xu,xt⟩ := back
    obtain_dep ⟨z,xz⟩ := m.value_l (m.trans u (m.src_l ub) x xu)
    exact ⟨x,xu,(read x y).mpr ⟨xu,z,xz,(m.entry_l Z hw xz ty pp).mp xt⟩⟩
  · intro x y a b xa yb
    obtain_dep ⟨_,z,xz,za⟩ := (read x a).mp xa
    obtain_dep ⟨_,t,yt,tb⟩ := (read y b).mp yb
    exact (m.mem_l Z hw xz yt).trans (top.mem_l Z hw za tb)

end YesMetaZFC.SetTheory
