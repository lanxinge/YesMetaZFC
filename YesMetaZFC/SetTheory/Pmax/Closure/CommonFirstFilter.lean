import YesMetaZFC.SetTheory.Pmax.Closure.CommonOldCoordinates
import YesMetaZFC.SetTheory.Pmax.Closure.CommonRowImages
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCriticalTail
import YesMetaZFC.SetTheory.Pmax.Condition.SeedCollapse

/-! # 共同超滤子的行迹是普通尾段实际采用的第一个滤子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同时超幂真正延长原普通历史。第一个尾段滤子在原行上的值正好是共同超滤子的迹。 -/
theorem Cl_limit_row_table_d.successor_first_filter_l
    {ω Ω z δ a E F N J X U R G c P C T V e D k b B β i l Y W L J₀ Y' : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ i L A, Rd_entry_d i L J → M.mem A L → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (be : Rd_entry_d b β e)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (ij : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lj : Rd_entry_d l J₀ J) (iy' : Rd_entry_d i Y' D) :
    ∃ j p, ∃ root : Co_pmax_condition_d Z ω Ω z p,
      ∃ v w : Fin 19 → M.Domain, ∃ g σ s H,
      Rd_entry_d i p E ∧ Cl_limit_record_d ω z δ a p v ∧ v 12 = Y ∧ v 15 = L ∧
      M.IsSetInjectionFromTo I j X V ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) ∧
      (∀ n, Rd_entry_d (v n) (w n) j) ∧ w 10 = β ∧ Cl_limit_record_d ω z β (w 17) p w ∧
      Co_trans_history_d Z ω z root.c root.k.val root.J.val (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      (∀ t, (t = δ ∨ M.mem t δ) → Co_history_stage_same_d t (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)) ∧
      It_map_d (w 4) δ β g ∧ (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
      Wc_iso_d Y' T (w 12) σ ∧ (∀ x y, Rd_entry_d x y σ ↔ M.mem x Y' ∧ Rd_entry_d x y e) ∧
      M.SuccessorOf s δ ∧ Rd_entry_d s H (w 5) ∧
      ∀ A, M.mem A H ↔ M.mem A Y ∧ M.MemberSubset A δ ∧ M.mem A U := by
  have kb := (raw.critical i Y' iy').1
  have kG := model.map.projection.input_mem_of_pairMember kb
  have constant : Cl_const0_d δ G P δ b := ⟨k,kG,kb,fun t ht => (raw.critical_const t δ).mpr ⟨ht,rfl⟩⟩
  obtain_dep ⟨_,_,j,_,_,_,inj,read,jd,δβ,fix,trace⟩ := h.common_seed_l CM wf hw u sub norm avoid rel pool model iso constant be
  obtain_dep ⟨p,_,root,v,w,g,ip,_,_,cert,vy,vj,img,wβ,record,new,same,edge,values⟩ :=
    h.archive_tail_l CM wf hw zero ef u sub norm (avoid l J₀ · lj ·) rel pool model raw iso inj.1 read
      δβ jd fix il iy ij lw lj
  have check := record.1
  obtain_dep ⟨σ,rowIso,restrict⟩ := h.row_image_l CM hw model.map raw iso inj.1 read iy iy' (vy ▸ img 12)
  obtain_dep ⟨_,basis⟩ := root.row_l Z wf hw
  obtain_dep ⟨orig,len,cd,tr,mem,zp,kp,_,jl,_⟩ := cl_limit_record_read_l Z hw root basis cert
  obtain_dep ⟨_,_,_,row₀,_⟩ := h.theory i Y L iy ij
  have zd : M.mem z δ := by
    have zα := (orig.diagram.model_domain z).mpr ⟨root.c,orig.first⟩
    exact ((len z).mp zα).resolve_right (fun e => by
      obtain_dep ⟨t,td⟩ := row₀.limit.2.1
      exact zero t ((e t).mpr td))
  have δc := ((same δ (.inl rfl)).model (v 11)).mp cd
  have rootLeg := ((same δ (.inl rfl)).arrows z (.inr zd) (v 14)).mp zp
  have map := new.diagram.elementary z δ (v 14) root.c root.D root.R (v 11) (v 12) (v 13)
    rootLeg new.first δc root.src.1 mem.1
  obtain_dep ⟨κ,L',Q,kκ,jL',_,row⟩ := basis.image_l Z hw tr mem map
  have κδ := map.1.1.1.2 _ _ _ kκ kp
  have eL := (map.1.1.1.2 _ _ _ jL' jl).trans vj
  subst κ L'
  have src : Co_row_d Z ω (v 11) (v 12) (v 13) δ L Q := row
  have len' : M.SuccessorOf (w 1) β := wβ ▸ check.2.1
  have βin := len'.predecessor_mem
  have βord := new.diagram.order.ordinal.mem βin
  obtain_dep ⟨s,os,ds⟩ := KP.ordinal_successor_l K src.limit.1
  have sβ : s = β ∨ M.mem s β := ordinal_subset_cases_l K os βord (fun t ht =>
    ((ds t).mp ht).elim (βord.transitive δ δβ t) (fun e => (Z.1.eq_of_same_members t δ e).symm ▸ δβ))
  have sin := sβ.elim (fun e => e.symm ▸ βin) (new.diagram.order.ordinal.transitive β βin s)
  obtain_dep ⟨d,C₁,S,sd,tr₁,m₁⟩ := new.rows s sin
  obtain ⟨g₁,leg₁⟩ := new.leg_l Z sin (.inr ds.predecessor_mem)
  obtain_dep ⟨H,sH,step⟩ := new.steps.2 s δ sin ds
  have succ := step (v 14) δ L (v 11) (v 12) (v 13) d C₁ S g₁
    rootLeg kp (vj ▸ jl) δc mem.1 sd m₁.1 leg₁
  obtain_dep ⟨θ,dθ,δθ,_,hQ,seed⟩ := co_succ_seed_l Z hw tr mem src.kp src.kappa_mem src.power_mem src.ideal_mem
    src.limit src.theory src.power src.bounded src.ideal src.normal tr₁ m₁ succ
  have zs := os.transitive δ ds.predecessor_mem z zd
  obtain ⟨p₁,zp₁⟩ := new.leg_l Z sin (.inr zs)
  have pθ := new.diagram.comp z δ s (v 14) g₁ p₁ rootLeg leg₁ zp₁ _ _ _ kp dθ
  obtain ⟨f₁,leg₂⟩ := new.leg_l Z βin sβ
  have δδ := co_history_tail_fixed_l Z wf hw zero new.diagram new.linear new.steps new.limits
    (fun i c ic => by
      obtain_dep ⟨X,R,tr,sm⟩ := new.model_l Z ic
      exact ⟨X,R,tr,sm⟩) basis new.first sd m₁ tr₁ zp₁ pθ β βin sβ f₁ leg₂ δ δθ
  have βtip : Rd_entry_d β (w 11) (w 3) := wβ ▸ check.2.2.2.1
  have βrow := (co_member0_iff_l K).mp check.2.2.2.2.1
  have fstep := new.diagram.elementary δ s g₁ (v 11) (v 12) (v 13) d C₁ S leg₁ δc sd mem.1 m₁.1
  have ftail := new.diagram.elementary s β f₁ d C₁ S (w 11) (w 12) (w 13) leg₂ sd βtip m₁.1 βrow.2.1
  have agree A (aQ : M.mem A Q) : M.mem A H ↔ M.mem A U := by
    have aY := src.transitive Q src.power_mem A aQ
    obtain_dep ⟨x,xC,ax⟩ := fstep.1.1.2.2 A aY
    obtain_dep ⟨y,_,xy⟩ := ftail.1.1.2.2 x xC
    have ay := new.diagram.comp δ s β g₁ f₁ g leg₁ leg₂ edge A x y ax xy
    have ty := ((values A y).mp ay).2
    exact (seed A x aQ ax).symm.trans
      ((Smap_d.member_l I Z hw m₁ βrow.2 ftail δδ xy).trans (trace A y ((src.power A).mp aQ).2 ty))
  refine_pack ⟨j,p,root,v,w,g,σ,s,H,ip,cert,vy,vj,inj,read,img,wβ,record,new,same,edge,values,
    rowIso,restrict,ds,sH,?_⟩
  intro A
  refine ⟨fun ha => ?_,fun ⟨ay,ad,au⟩ => (agree A ((src.power A).mpr ⟨vy.symm ▸ ay,ad⟩)).mpr au⟩
  obtain_dep ⟨ay,ad⟩ := (src.power A).mp (hQ A ha)
  exact ⟨vy ▸ ay,ad,(agree A (hQ A ha)).mp ha⟩

/-- 给定原极限行内任意一个正集，直接得到经过指定种子的共同超幂和原普通历史。 -/
theorem Cl_limit_row_table_d.seeded_successor_history_l {ω Ω z δ a E F N J X i Y L A : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
    (ay : M.mem A Y) (pos : Ideal.Id_pos_d δ L A) :
    ∃ U R G c P C T V e β D k b B Y', M.mem A U ∧ Sf_ultra_d X δ U ∧ Cl_normal_d X δ U ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Cl_raw_row_table_d CM ω δ N C T P G D k b B ∧
      Wc_iso_d C T V e ∧ Rd_entry_d b β e ∧ Rd_entry_d i Y' D ∧
      ∃ j p, ∃ root : Co_pmax_condition_d Z ω Ω z p, ∃ v w : Fin 19 → M.Domain, ∃ g σ s H,
      Rd_entry_d i p E ∧ Cl_limit_record_d ω z δ a p v ∧ M.IsSetInjectionFromTo I j X V ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) ∧
      (∀ n, Rd_entry_d (v n) (w n) j) ∧ w 10 = β ∧ Co_strength_check0_d w ∧
      Co_trans_history_d Z ω z root.c root.k.val root.J.val (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      (∀ t, (t = δ ∨ M.mem t δ) → Co_history_stage_same_d t (v 3) (w 3) (v 4) (w 4) (v 5) (w 5)) ∧
      It_map_d (w 4) δ β g ∧ (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
      Wc_iso_d Y' T (w 12) σ ∧ (∀ x y, Rd_entry_d x y σ ↔ M.mem x Y' ∧ Rd_entry_d x y e) ∧
      M.SuccessorOf s δ ∧ Rd_entry_d s H (w 5) ∧ M.mem A H ∧
      ∀ B, M.mem B H ↔ M.mem B Y ∧ M.MemberSubset B δ ∧ M.mem B U := by
  obtain_dep ⟨_,U,_,aU,sub,u,norm,avoid⟩ := h.seed_l CM hw iy il ay pos
  obtain_dep ⟨_,R,G,c,P,C,T,k,b,B,β,_,D,V,e,_,rel,pool,model,raw,_,_,_,_,iso,be⟩ :=
    h.simultaneous_successor_l CM wf hw zero hΩ ef sub u norm avoid
  have iw := (h.models.2 i).mpr ⟨Y,iy⟩
  obtain_dep ⟨l,sl,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨W,lY⟩ := (h.models.2 l).mp lw
  obtain_dep ⟨L',lj⟩ := (h.ideals.2 l).mp lw
  obtain_dep ⟨Y',iy'⟩ := (raw.function.2 i).mp iw
  obtain_dep ⟨j,p,root,v,w,g,σ,s,H,ip,cert,_,_,inj,valuesJ,img,wβ,check,new,same,edge,values,
    rowIso,cut,ds,sH,read⟩ :=
    h.successor_first_filter_l CM wf hw zero ef u sub norm avoid rel pool model raw iso be
      sl.predecessor_mem iy il lY lj iy'
  exact_pack ⟨U,R,G,c,P,C,T,V,e,β,D,k,b,B,Y',aU,u,norm,rel,pool,model,raw,iso,be,iy',
    j,p,root,v,w,g,σ,s,H,ip,cert,inj,valuesJ,img,wβ,check.1,new,same,edge,values,
    rowIso,cut,ds,sH,(read A).mpr ⟨ay,pos.1,aU⟩,read⟩

end YesMetaZFC.SetTheory.Pmax
