import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedExtension

/-! # 指定一对原集合后比较见证在原锥下稠密 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 对任意给定的原条件锥，先搬运原集合，再把所得比较精确写回原根的加强档案。 -/
theorem cl_paired_dense_l {ω Ω Λ m B₀ K₀ A z p r U V W : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p) (R : Co_pmax_condition_d Z ω Ω z r)
    (below : p = r ∨ Co_pmax_lt_d Z P R)
    (uP : M.mem U P.D) (vP : M.mem V P.D) (wP : M.mem W P.D)
    (uκ : M.MemberSubset U P.k.val) (vp : Id_pos_d P.k.val P.J.val V)
    (wp : Id_pos_d P.k.val P.J.val W) (dis : Cl_pair_disjoint_d V W) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z R Q ∧
      ∃ t, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q t ∧ Cl_paired_in_d Q.D Q.k.val (t 14) U V := by
  obtain ⟨P₀,root⟩ := P.row_l Z wf hw
  have extension {r} (R : Co_pmax_condition_d Z ω Ω z r) {U V W}
      (uR : M.mem U R.D) (vR : M.mem V R.D) (wR : M.mem W R.D)
      (uκ : M.MemberSubset U R.k.val) (vp : Id_pos_d R.k.val R.J.val V)
      (wp : Id_pos_d R.k.val R.J.val W) (dis : Cl_pair_disjoint_d V W) :
      ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z R Q ∧
        ∃ t, Cl_chain_archive_d ω z R.c R.k.val R.J.val R.a.val q t ∧ Cl_paired_in_d Q.D Q.k.val (t 14) U V := by
    obtain ⟨q,j,Q,count,at₀,mark⟩ := cl_pmax_paired_prepare_l CM hw wf hΩ hΛ wΛ cof Λm meas b₀ k₀ la sub
      zero R uR vR wR uκ vp wp dis
    have lt : Co_pmax_lt_d Z R Q := ⟨count,(co_strength_at_iff_l Z R Q).mpr ⟨j,at₀⟩⟩
    obtain ⟨_,row⟩ := R.row_l Z wf hw
    obtain ⟨t,arc,_⟩ := cl_strength_archive_l CM wf hw zero R Q lt
    exact ⟨q,Q,lt,t,arc,(cl_chain_archive_arrow_l CM wf hw zero R Q row at₀ arc).symm ▸ mark⟩
  rcases below with rfl | pr
  · obtain ⟨q,Q,lt,t,arc,mark⟩ := extension P uP vP wP uκ vp wp dis
    exact ⟨q,Q,(cl_strength_code_iff_l Z P R Q Q).mp lt,t,arc,mark⟩
  obtain ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P R pr
  obtain ⟨own,_,_,jR,hist,tip,rd,tr,sm,zr,kr,zp⟩ := cl_chain_archive_read_l Z hw P R root av
  have e := hist.diagram.elementary z R.k.val (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zr hist.first rd P.src.1 sm.1
  obtain ⟨U',uY,uu⟩ := e.1.1.2.2 U uP
  obtain ⟨V',vY,vv⟩ := e.1.1.2.2 V vP
  obtain ⟨W',wY,ww⟩ := e.1.1.2.2 W wP
  have subR := R.transitive (v 12) (own 12)
  have u'κ := (e.subset_l Z hw P.transitive tr P.src sm uu kr).mp uκ
  have arch := av
  obtain ⟨_,_,_,cert,_,_,vJ,_,_,_,_⟩ := arch
  obtain ⟨_,_,_,_,_,_,jJ₀,_,trace₀⟩ := cert
  have trace : Co_ns_trace0_d (v 15) (v 12) R.J.val := jR ▸ trace₀
  have jJ : Rd_entry_d P.J.val (v 15) (v 14) := vJ ▸ jJ₀
  have pos {B B'} (b : Rd_entry_d B B' (v 14)) (bpos : Id_pos_d P.k.val P.J.val B) : Id_pos_d R.k.val R.J.val B' :=
    ⟨(e.subset_l Z hw P.transitive tr P.src sm b kr).mp bpos.1,fun h =>
      bpos.2 ((e.member_l I Z hw P.src sm b jJ).mpr (trace.2 B' (e.1.1.output_mem_of_pairMember b) h))⟩
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => W),fun _ => V⟩
  let η : Env M 2 := ⟨Fin.cases V' (fun _ => W'),fun _ => V'⟩
  let φ := cl_pair_disjoint_m (.bound (0 : Fin 2)) (.bound 1)
  have dis' := (cl_pair_disjoint_sat_l η ..).mp ((smap_delta_l I Z hw P.transitive tr P.src sm e φ
    (cl_pair_disjoint_m_freeClosed _ _ rfl rfl) (.forallMem _ (.neg (.mem ..))) ρ η (Fin.cases vv fun _ => ww)).mp
    ((cl_pair_disjoint_sat_l ρ ..).mpr dis))
  obtain ⟨q,Q,rq,u,au,mark⟩ := extension R (subR _ uY) (subR _ vY) (subR _ wY) u'κ (pos vv vp) (pos ww wp) dis'
  have pq := co_pmax_lt_trans_l CM wf hw zero P R Q pr rq
  obtain ⟨_,rrow⟩ := R.row_l Z wf hw
  obtain ⟨w,aw,_⟩ := cl_strength_archive_l CM wf hw zero P Q pq
  obtain ⟨⟨t,rt,restrict⟩,_,_⟩ := cl_chain_archive_join_l CM wf hw zero P R Q root rrow pr rq av au aw
  obtain ⟨_,_,_,_,wh,_,_,_,_,zw,_,_⟩ := cl_chain_archive_read_l Z hw P Q root aw
  have before := ((cl_chain_archive_prefix_l CM wf hw zero P R Q root pr rq av aw _ tip.predecessor_mem).arrows z
    (hist.diagram.order.forward _ _ (hist.diagram.map_bound_l Z zr)) _).mp zr
  obtain ⟨γ,γQ,π,πQ,D,dQ,U'',uQ,V'',vQ,C,cQ,cert⟩ := mark
  obtain ⟨uu',vv',compare⟩ := cert
  have aU := wh.diagram.comp z R.k.val Q.k.val (v 14) t (w 14) before rt zw U U' U'' uu ((restrict U' U'').mpr ⟨uY,uu'⟩)
  have bV := wh.diagram.comp z R.k.val Q.k.val (v 14) t (w 14) before rt zw V V' V'' vv ((restrict V' V'').mpr ⟨vY,vv'⟩)
  exact ⟨q,Q,rq,w,aw,γ,γQ,π,πQ,D,dQ,U'',uQ,V'',vQ,C,cQ,aU,bV,compare⟩

end YesMetaZFC.SetTheory.Pmax
