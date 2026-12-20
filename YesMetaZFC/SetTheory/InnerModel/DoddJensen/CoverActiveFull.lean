import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveOmission

/-! # 全长生成壳坍塌到原层

坍塌临界列的值域是 θ 中的闭无界集。用同一个背景滤子比较层号，
较小层的后继若包含遗漏集合，就违背原层所有低表已可读。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n m F G L A C : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h θ)
  (club : Oc_club_filter_d θ L) (cut : Ra_cut_d L T V)
include r club cut


theoremₛ full_l : r.R = W := by
  have bt := r.height_l Z rfl
  have reg : M.IsRegularCardinal I r.β := bt.symm ▸ h.regular
  have filter : Oc_club_filter_d r.β L := bt.symm ▸ club
  obtain ⟨lr,dr⟩ := r.trace_l Z (fun _ h => ((filter _).mp h).1) (r.club_read_l Z reg filter r.R)
  have wt x xw := h.gap.inside x ((ja_step_spec_l K h.t.step).2.1 x xw)
  have lw : Ja_value_d L h.t.a W := ja_value_congr_l K h.t.old h.t.layer fun x xw =>
    ((ra_cut_iff_l.mp h.t.cut x).trans (and_iff_right xw)).trans
      ((ra_cut_iff_l.mp cut x).trans (and_iff_right (wt x xw)))
  rcases KP.ordinal_trichotomy_l k r.index h.t.old with eq | lt | gt
  · exact ja_value_unique_l K (eq ▸ lr) lw
  · obtain_dep ⟨D,step⟩ := ja_step_exists_l K L r.R
    have meet A B (al : M.mem A L) (bl : M.mem B L) : ∃ i, M.mem i A ∧ M.mem i B := by
      obtain_dep ⟨_,E,ce,ea⟩ := (filter A).mp al
      obtain_dep ⟨_,H,ch,hb⟩ := (filter B).mp bl
      obtain_dep ⟨J,cj,both⟩ := oc_inter_club_l I Z h.t.omega (r.omega_l Z) reg ce ch
      obtain_dep ⟨i,ij,_⟩ := cj.2 ω (r.omega_l Z)
      obtain ⟨ie,ih⟩ := (both i).mp ij
      exact ⟨i,ea _ ie,hb _ ih⟩
    have xd := r.successor_l Z lr dr meet step (r.club_read_l Z reg filter D)
    have xw := (ja_value_equation_l K lw h.mark.x).mpr ⟨r.b,lt,r.R,lr,D,step,xd⟩
    have sub i ix := ((h.mark.read i).mp ix).1
    have bd := h.mark.bound.imp (fun a i ix => a i (sub i ix)) (fun a i ix => a i (sub i ix))
    have ve := h.height.transitive _ h.mark.small _ h.mark.low
    exact (h.mark.missing (h.gap.old _ ve _ xw bd)).elim
  · exact (KP.mem_irrefl_d k _ (r.bound _ gt)).elim

theoremₛ self_l (mf : Rd_entry_d m F P) (low : M.mem m n ∨ m = n) :
    ∃ G, Rd_entry_d m G P ∧ Ra_comm_d r.e G F := by
  have bt := r.height_l Z rfl
  have rw := r.full_l Z club cut
  have reg : M.IsRegularCardinal I r.β := bt.symm ▸ h.regular
  have filter : Oc_club_filter_d r.β L := bt.symm ▸ club
  have cr := r.club_read_l Z reg filter Y
  have read : Dj_tail_read_d θ r.c r.β V Y :=
    ⟨fun _ _ xv => cr.meet (cut.1 _ xv).2,fun x xy ev => cut.2 x (h.gap.inside x xy) (cr.accept xy ev)⟩
  have active : Nonempty (Ra_measured_m k ω r.β V r.R Y P) := by
    rw [bt,rw]
    exact ⟨h.t⟩
  obtain ⟨u⟩ := active
  have vr := (r.trace_l Z (fun x xv => ((filter x).mp (cut.1 _ xv).2).1)
    (F := V) ⟨fun _ _ xv => read.meet xv,fun _ xr => read.accept ((ja_step_spec_l K u.step).2.1 _ xr)⟩).2
  exact r.pull_l Z u (ra_cut_unique_l Z.1 u.cut vr) read mf low

/-- 任一同级闭集沿逆坍塌的逐点像仍是同级闭集。 -/
theoremₛ image_l (cl : Ra_mclosed_d W P n C)
    (im : ∀ y, M.mem y A ↔ ∃ x, M.mem x C ∧ Rd_entry_d x y r.e) : Ra_mclosed_d W P n A := by
  have sub : M.MemberSubset C r.R := (r.full_l Z club cut).symm ▸ cl.1
  have map := r.delta_l Z
  have take x (xc : M.mem x C) := map.inject.1.2.2 x (sub x xc)
  refine ⟨?_,?_,?_⟩
  · intro y ya
    obtain_dep ⟨_,_,xy⟩ := (im _).mp ya
    exact map.inject.1.output_mem_of_pairMember xy
  · intro o a b c aa ba ca y val
    obtain_dep ⟨s,sc,sa⟩ := (im a).mp aa
    obtain_dep ⟨t,tc,tb⟩ := (im b).mp ba
    obtain_dep ⟨p,pc,pc'⟩ := (im c).mp ca
    obtain_dep ⟨x,xc,v⟩ := cl.2.1.exists_l k o sc tc pc
    obtain_dep ⟨z,_,xz⟩ := take x xc
    obtain_dep ⟨_,_,_,_,src,dst,f⟩ := r.embedding
    have vz := ((f.s0_l I).rud_l I k src dst (r.trans_l Z) (h.t.base_l Z).trans o sa tb pc' xz).mp v
    exact (im y).mpr ⟨x,xc,rd_fun_unique_l Z.1 vz val ▸ xz⟩
  · intro F nf a aa y ay
    obtain_dep ⟨x,xc,xa⟩ := (im a).mp aa
    obtain_dep ⟨G,ng,comm⟩ := r.self_l Z club cut nf (.inr rfl)
    obtain_dep ⟨z,_,xz⟩ := (h.t.bound_l Z ng).2.1 x (cl.1 _ xc)
    exact (im y).mpr ⟨z,cl.2.2 _ ng x xc _ xz,comm x a z y xa xz ay⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
