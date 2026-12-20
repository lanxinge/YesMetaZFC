import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveDecisionTail

/-! # 连续临界列与闭无界滤子

含列的某个尾段足以属于滤子。反方向只取任意给定指标之后的一个交点。
只有当集合在坍塌层中时，才用尾段判定把后一个结论加强到包含尾段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i j l x y z w F A : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ range_l : ∃ E, Oc_club_d r.β E ∧ M.IsRangeOf I E r.c := by
  have fn := fn0_function_l k r.column
  let c := r.c
  obtainₛ E,ran := ⟪ranₛ(c)⟫ via fn
  have ord : M.IsOrdinalValuedSequence I c l :=
    ⟨⟨r.limit.1,fn.1,fn.2.1⟩,fun _ _ _ ix => r.ordinal.mem (r.column.bound_l ix).2⟩
  have inc : M.IsIncreasingOrdinalSequence I c l :=
    ⟨ord,fun _ _ _ _ ij _ _ => r.inc_l Z ij⟩
  have cof : M.IsCofinalOrdinalSequence I c l r.β := by
    refine ⟨r.limit_l Z,inc,⟨r.ordinal,ord,E,ran,?_⟩,fun _ _ _ ix => (r.column.bound_l ix).2⟩
    intro x
    constructor
    · intro xb
      obtain_dep ⟨i,y,_,iy,xy⟩ := r.cofinal_l Z xb
      exact ⟨y,(ran y).mpr ⟨i,iy⟩,xy⟩
    · rintro ⟨y,ye,xy⟩
      obtain_dep ⟨_,iy⟩ := (ran y).mp ye
      exact r.ordinal.transitive _ (r.column.bound_l iy).2 _ xy
  have cont : M.IsContinuousOrdinalSequence I c l := by
    refine ⟨ord,?_⟩
    intro i il x h
    obtainₛ g,cut := ⟪c ↾ i⟫ using I
    obtainₛ D,rd := ⟪ranₛ(g)⟫ via cut.isSetFunction fn.1, cut.isDomainOf fn.2.1 (r.limit.1.transitive i il)
    refine ⟨g,D,cut,rd,?_⟩
    intro w
    constructor
    · intro wx
      obtain_dep ⟨j,y,ji,jy,wy⟩ := r.cont_l Z h.1 h.2 wx
      exact ⟨y,(rd y).mpr ⟨j,(cut.2 j y).mpr ⟨ji,jy⟩⟩,wy⟩
    · rintro ⟨y,yd,wy⟩
      obtain_dep ⟨j,jg⟩ := (rd y).mp yd
      obtain ⟨ji,jy⟩ := (cut.2 j y).mp jg
      exact (r.ordinal.mem (r.column.bound_l h.2).2).transitive _ (r.inc_l Z ji jy h.2) _ wy
  exact ⟨E,oc_normal_range_club_l I Z cof cont ran,ran⟩

theoremₛ club_read_l (reg : M.IsRegularCardinal I r.β) (club : Oc_club_filter_d r.β F) (A : M.Domain) :
    Dj_tail_read_d l r.c r.β F A := by
  obtain_dep ⟨E,ce,ran⟩ := r.range_l Z
  have above {i j x y} (ix : Rd_entry_d i x r.c) (jy : Rd_entry_d j y r.c) (xy : M.mem x y) :
      ¬ M.mem j i := fun ji => KP.mem_irrefl_d k y
    ((r.ordinal.mem (r.column.bound_l jy).2).transitive x xy y (r.inc_l Z ji jy ix))
  constructor
  · intro x i xf il
    obtain_dep ⟨z,_,iz⟩ := r.column.2.1 i il
    obtain_dep ⟨_,D,cd,dx⟩ := (club x).mp xf
    obtain_dep ⟨C,cc,both⟩ := oc_inter_club_l I Z h.t.omega (r.omega_l Z) reg ce cd
    obtain_dep ⟨y,yc,zy⟩ := cc.2 z (r.column.bound_l iz).2
    obtain ⟨ye,yd⟩ := (both y).mp yc
    obtain_dep ⟨j,jy⟩ := (ran y).mp ye
    exact ⟨j,y,(r.column.bound_l jy).1,above iz jy zy,jy,dx y yd⟩
  · rintro x _ ⟨sub,i,il,tail⟩
    obtain_dep ⟨z,zb,iz⟩ := r.column.2.1 i il
    obtain_dep ⟨D,cd,cut⟩ := oc_tail_club_l k (r.limit_l Z) zb
    obtain_dep ⟨C,cc,both⟩ := oc_inter_club_l I Z h.t.omega (r.omega_l Z) reg ce cd
    refine (club x).mpr ⟨sub,C,cc,?_⟩
    intro y yc
    obtain ⟨ye,yd⟩ := (both y).mp yc
    obtain_dep ⟨j,jy⟩ := (ran y).mp ye
    obtain_dep ⟨v,vx,jv⟩ := tail j (r.column.bound_l jy).1 (above iz jy ((cut y).mp yd).2)
    exact (fn0_function_l k r.column).1.2 _ _ _ jv jy ▸ vx

theoremₛ trace_l (bound : ∀ x, M.mem x F → M.MemberSubset x r.β)
    (read : Dj_tail_read_d l r.c r.β F r.R) : Ja_value_d F r.b r.R ∧ Ra_cut_d F r.R r.D := by
  have agree x (xr : M.mem x r.R) : M.mem x r.D ↔ M.mem x F := by
    refine ⟨fun xd => read.accept xr (((r.level_l Z).2.2.2 x xr).mp xd),?_⟩
    intro xf
    obtain_dep ⟨i,il,tail⟩ := r.decision_l Z xr (bound x xf)
    obtain_dep ⟨j,z,jl,ji,jz,zx⟩ := read.meet xf il
    exact (tail j z jl ji jz).mp zx
  exact ⟨ja_value_congr_l K r.index r.layer agree,fun x xd =>
    ⟨r.sub_l Z _ xd,(agree x (r.sub_l Z _ xd)).mp xd⟩,fun x xr => (agree x xr).mpr⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
