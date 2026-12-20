import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRun
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveInvariant
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredFirst

/-! # 首段程序壳上方的临界点

给定一个测度正集，可以把下一临界点移入其中。前缀的每个值固定，
根常数固定，程序图也固定，故整个先前生成的壳逐点不动。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n a b R S i x z D A : M.Domain}

structure Dj_marked_m (k : M.Models KP) (ω η B d X U θ T V W Y P n : M.Domain) where
  r : Dj_high_run_m k d X U θ T V
  t : Ra_measured_m k ω θ V W Y P
  a : M.Domain
  s : M.Domain
  q : M.Domain
  mark : Dj_mark_m ω η B W P n s q
  root : ∃ p, Rd_entry_d p q r.f
  regular : M.IsRegularCardinal (kp_pair_l k) θ
  sub : M.MemberSubset U X
  height : M.IsOrdinal η
  above : M.MemberSubset η d
  low : M.MemberSubset η θ
  degree : M.mem n ω
  gap : Dj_active_gap_d η B θ T V a W Y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_active_degree_d.marked_l (run : Dj_iterate_d k d X U θ θ T V)
    (t : Ra_measured_m k ω θ V W Y P) (reg : M.IsRegularCardinal I θ)
    (ux : M.MemberSubset U X) (lim : M.IsLimitOrdinal η) (ed : M.MemberSubset η d)
    (et : M.MemberSubset η θ) (we : M.mem ω η)
    (src : Dj_active_gap_d η B d X U b R S) (dst : Dj_active_gap_d η B θ T V a W Y)
    (deg : Dj_active_degree_d ω η B W P n) :
    ∃ h : Dj_marked_m k ω η B d X U θ T V W Y P n, h.t = t := by
  obtain ⟨r⟩ := run.run_l Z
  obtain_dep ⟨s,q,root,⟨mark⟩⟩ := deg.root_l Z t (r.leg_l Z) ux lim ed we src dst
  exact ⟨⟨r,t,a,s,q,mark,root,reg,ux,lim.1,ed,et,deg.1,dst⟩,rfl⟩

namespace Dj_marked_m
variable (h : Dj_marked_m k ω η B d X U θ T V W Y P n)
local_alias "Span" => Ra_mspan_d W P n h.s h.q h.r.N
include h

theoremₛ naturals_l : M.MemberSubset ω h.s := h.mark.ordinal.transitive _ h.mark.naturals

theoremₛ span_l (i : M.Domain) : ∃ A, Span i A := by
  apply h.t.span_l Z
  exact ⟨fun x xs => h.t.tall _ (h.low _ (h.height.transitive _ h.mark.small _ xs)),
    h.mark.member,fun _ _ _ e => h.t.tall _ (h.r.column.bound_l e).2⟩

theoremₛ later_l (it : M.mem i θ) (dv : M.mem D V) :
    ∃ j y, M.mem i j ∧ Rd_entry_d j y h.r.N ∧ M.mem y D := by
  have st := h.r.stage_l Z
  have sub := ((h.r.leg_l Z).base_l Z h.sub).2.1
  obtain_dep ⟨l,lt,tail⟩ := h.r.tail_l Z (sub D dv) (st.ultra.base.bounds D dv)
  have next : ∃ j, M.mem j θ ∧ M.mem i j ∧ M.mem l j := by
    rcases st.ordinal.compare_eq_l Z.1 it lt with rfl | il | li
    · obtain_dep ⟨j,jt,ij⟩ := st.limit_l.2.2 i it
      exact ⟨j,jt,ij,ij⟩
    · obtain_dep ⟨j,jt,lj⟩ := st.limit_l.2.2 l lt
      exact ⟨j,jt,(st.ordinal.mem jt).transitive l lj i il,lj⟩
    · obtain_dep ⟨j,jt,ij⟩ := st.limit_l.2.2 i it
      exact ⟨j,jt,ij,(st.ordinal.mem jt).transitive i ij l li⟩
  obtain_dep ⟨j,jt,ij,lj⟩ := next
  obtain_dep ⟨y,_,jy⟩ := h.r.column.2.1 j jt
  exact ⟨j,y,ij,jy,(tail j y (.inr lj) jy).mp dv⟩

theoremₛ fresh_l (a : Span i A) (iz : Rd_entry_d i z h.r.N) (dv : M.mem D V) :
    ∃ y g, M.mem y D ∧ Rd_entry_d z y g ∧ Dj_base_d k θ T V θ T V g ∧
      (∀ x, M.mem x A → Rd_entry_d x x g) ∧ Rd_entry_d W W g ∧
      ∀ m F, Rd_entry_d m F P → Rd_entry_d F F g := by
  obtain_dep ⟨j,y,ij,jy,yd⟩ := h.later_l Z (h.r.column.bound_l iz).1 dv
  obtain_dep ⟨g,m,zy,base,old⟩ := h.r.shift_l Z h.sub h.regular ij iz jy
  have root := ((h.r.leg_l Z).base_l Z h.sub).2.2.2
  have low x (xe : M.mem x η) := base x x (root x (h.above x xe))
  have ww := h.gap.fixed_l Z m h.height low
  have prog l F (lf : Rd_entry_d l F P) := h.gap.program_l Z m h.height low h.t lf
  refine ⟨y,g,yd,zy,m,?_,ww,prog⟩
  obtainₛ C,read := ⟪x ∈ W | rd_entry0_sat_l(x,x,g)⟫
  have seeds : Ra_mseeds_d h.s h.q h.r.N i C := by
    obtain_dep ⟨p,pq⟩ := h.root
    refine ⟨?_,(read _).mpr ⟨h.mark.member,base p _ pq⟩,fun l li x lx =>
      (read _).mpr ⟨h.t.tall x (h.r.column.bound_l lx).2,old l x li lx⟩⟩
    intro x xs
    have xe := h.height.transitive _ h.mark.small x xs
    exact (read x).mpr ⟨h.t.tall _ (h.low _ xe),low x xe⟩
  have cw : M.MemberSubset C W := fun x xc => ((read x).mp xc).1
  have fix x xc := ((read x).mp xc).2
  have wt x (xw : M.mem x W) := m.trans W ((m.inject_l Z).1.input_mem_of_pairMember ww) x xw
  obtain_dep ⟨_,_,_,_,src,dst,map⟩ := m.graph
  have cl : Ra_mclosed_d W P n C := by
    refine ⟨cw,?_,?_⟩
    · intro o a b c ac bc cc x val
      have xw := (h.t.base_l Z).closed o a b c (cw _ ac) (cw _ bc) (cw _ cc) x val
      obtain_dep ⟨u,_,xu⟩ := map.inject.1.2.2 x (wt x xw)
      have vu := (map.rud_l I k src dst m.trans m.trans o (fix a ac) (fix b bc) (fix c cc) xu).mp val
      exact (read x).mpr ⟨xw,rd_fun_unique_l Z.1 vu val ▸ xu⟩
    · intro F nf a ac x ax
      have fn := h.t.bound_l Z nf
      have xw := (fn.bound_l ax).2
      obtain_dep ⟨u,_,xu⟩ := map.inject.1.2.2 x (wt x xw)
      have au := (map.entry_l k src dst m.trans m.trans (fix a ac) xu (prog _ _ nf)).mp ax
      exact (read x).mpr ⟨xw,(fn0_function_l k fn).1.2 a u x au ax ▸ xu⟩
  exact fun x xa => fix _ (a.2.2 _ seeds cl x xa)

end Dj_marked_m
end YesMetaZFC.SetTheory.InnerModel
