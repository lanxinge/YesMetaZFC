import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveCapture
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseOrderType

/-! # 临界点的坍塌值只取决于较早的壳

若 i 小于两次取壳的长度，则两个坍塌中的第 i 个临界点严格相等。
特别地，可在长度 ω 的小壳里判定某个有限位置是否越过 η。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i j l x y z w A L : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ enum_l (ix : Rd_entry_d i x r.c) (iz : Rd_entry_d i z h.r.N) :
    ∃ f, Dj_trace_enum_d z r.A x f := by
  have xz := r.point ix iz
  have xr := r.onto.1.1.input_mem_of_pairMember xz
  obtainₛ f,res := ⟪r.e ↾ x⟫ using I
  have fn := res.isSetFunctionFromTo r.onto.1.1 (r.trans_l Z x xr)
  have bound : Fn0_d x z f := (fn0_of_function_l k fn).retarget_l fun _ _ uv =>
    (r.mem_l Z ((res.2 _ _).mp uv).2 xz).mp ((res.2 _ _).mp uv).1
  refine ⟨f,r.ordinal.mem (r.column.bound_l ix).2,bound,?_,?_⟩
  · intro y yz
    constructor
    · intro ya
      obtain_dep ⟨v,_,vy⟩ := r.onto.2 y ya
      have vx := (r.mem_l Z vy xz).mpr yz
      exact ⟨v,vx,(res.2 _ _).mpr ⟨vx,vy⟩⟩
    · rintro ⟨v,_,vy⟩
      exact fn.output_mem_of_pairMember vy
  · intro _ _ _ _ _ _ _ _ uv xy
    exact r.mem_l Z ((res.2 _ _).mp uv).2 ((res.2 _ _).mp xy).2

theoremₛ prefix_l (a : Ra_mspan_d W P n h.s h.q h.r.N i A)
    (ix : Rd_entry_d i x r.c) (iz : Rd_entry_d i z h.r.N) : ∃ f, Dj_trace_enum_d z A x f := by
  obtain_dep ⟨f,p⟩ := r.enum_l Z ix iz
  exact ⟨f,p.congr_l fun _ => h.remove_l Z a iz r.limit.1 r.length (r.column.bound_l ix).1 r.span⟩

theoremₛ agree_l (u : Dj_reduced_m h j) (ix : Rd_entry_d i x r.c) (iy : Rd_entry_d i y u.c) :
    x = y := by
  obtain_dep ⟨_,iz,_⟩ := r.original_l Z ix
  obtain_dep ⟨_,a⟩ := h.span_l Z i
  obtain_dep ⟨_,p⟩ := r.prefix_l Z a ix iz
  obtain_dep ⟨_,q⟩ := u.prefix_l Z a iy iz
  exact p.unique_l Z q

omit r in
theoremₛ finite_l (u : Dj_reduced_m h ω) (big : Dj_reduced_m h θ)
    (club : Oc_club_filter_d θ L) (cut : Ra_cut_d L T V) :
    (∃ p, Ra_mgenerates_d W P n h.s p η) ∨ Fn0_d ω η u.c := by
  by_cases high : ∃ i x, Rd_entry_d i x u.c ∧ M.MemberSubset η x
  · obtain_dep ⟨i,x,ix,ex⟩ := high
    have iw := (u.column.bound_l ix).1
    obtain_dep ⟨y,_,iy⟩ := big.column.2.1 i (u.length _ iw)
    exact .inl (big.generates_l Z club cut iw iy ((u.agree_l Z big ix iy) ▸ ex))
  refine .inr (u.column.retarget_l ?_)
  intro i x ix
  rcases KP.ordinal_trichotomy_l k (u.ordinal.mem (u.column.bound_l ix).2) h.height with eq | lt | gt
  · exact (high ⟨i,x,ix,eq.symm ▸ fun _ h => h⟩).elim
  · exact lt
  · exact (high ⟨i,x,ix,(u.ordinal.mem (u.column.bound_l ix).2).transitive η gt⟩).elim

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
