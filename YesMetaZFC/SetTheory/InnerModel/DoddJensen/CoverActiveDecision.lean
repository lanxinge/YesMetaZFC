import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveHeight

/-! # 代表的逐点测度值在一个公共 club 上决定

每个实参只要求作一次二择。把少于 θ 个决定集同时相交，
即可在提升的不动点上读出商中的测度判定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ F T V v f R η L a W N j Ξ A E : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_decision_d / dj_decision_m (B i θ V f) bound in M using e :=
  ⟪∀ x, rd_entry0_sat_l(i,x,f) → x ⊆ θ → ∀ z ∈ B, z ∈ x ↔ x ∈ V⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable {t : Dj_collapse_m k R η L a W N j Ξ} {s : Dj_site_m t} (x : Dj_val_m s)

theoremₛ Dj_val_m.subset_l (tt : Rd_entry_d θ θ t.g) :
    x.on_d (fun u => M.MemberSubset u θ ↔ M.MemberSubset x.val θ) := by
  obtain_dep ⟨f,fw,out,con⟩ := t.constant_l Z s tt
  let y : Dj_val_m s := ⟨f,θ,fw,out⟩
  have test := x.delta₂_l Z y (P := M.MemberSubset)
    (φ := Formula.subset .newest (.bound 1)) (.atom ..) (by simp)
    (fun ρ => Formula.satisfies_subset_iff ρ .newest (.bound 1))
  exact (s.win.inter_l Z (s.win.principal_l Z s.coord) test).mono_l
    fun i hit u iu => hit.2 u θ iu (con i hit.1)

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
  (club : Oc_club_filter_d θ F) (st : Dj_stage_d θ T V) (cut : Ra_cut_d F T V)
include hw wt reg club st cut

theoremₛ Dj_stage_d.club_rows_l (vt : M.mem v θ) (fn : Fn0_d v T f) :
    ∃ H, Oc_club_d θ H ∧ ∀ ⦃i x⦄, Rd_entry_d i x f → M.MemberSubset x θ →
      ∀ z, M.mem z H → (M.mem z x ↔ M.mem x V) := by
  obtain_dep ⟨b,ob,lt⟩ := st.level
  let φ : BinarySchema 3 := ⟨closedₛ dj_decision_m⟩
  let ρ : Env M 3 := ⟨Fin.cases θ (Fin.cases V (fun _ => f)),fun _ => θ⟩
  have sat i B : φ.denote ρ i B ↔ Dj_decision_d B i θ V f := readₛ dj_decision_sat_l Z.1 _
  obtain_dep ⟨g,gn,choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := v) (Y := V) (by
    intro i iv
    obtain_dep ⟨x,xt,ix⟩ := fn.2.1 i iv
    suffices ∃ B, M.mem B V ∧ (M.MemberSubset x θ → ∀ z, M.mem z B → (M.mem z x ↔ M.mem x V)) by
      obtain_dep ⟨B,bv,read⟩ := this
      exact ⟨B,bv,(sat i B).mpr fun y iy => (fn0_function_l k fn).1.2 i x y ix iy ▸ read⟩
    by_cases low : M.MemberSubset x θ
    · by_cases xv : M.mem x V
      · exact ⟨x,xv,fun _ _ zx => iff_of_true zx xv⟩
      obtain_dep ⟨B,bt,diff⟩ := (ja_value_closed_l K ob lt).1.exists_l k .diff st.index xt st.index
      exact ⟨B,(st.ultra.decides x B xt low bt diff).resolve_left xv,
        fun _ z zb => iff_of_false ((diff z).mp zb).2 xv⟩
    · exact ⟨θ,st.ultra.base.top,fun h => (low h).elim⟩)
  have gf := (fn0_of_function_l k gn).mono_target_l (C := F) fun x xv => (cut.1 x xv).2
  obtain_dep ⟨H,ch,all⟩ := oc_filter_small_inter_l C hw wt reg vt club gf
  refine ⟨H,ch,?_⟩
  intro i x ix low z zh
  obtain_dep ⟨B,_,ib⟩ := gn.2.2 i (fn.bound_l ix).1
  exact (sat i B).mp (choose i B ib) x ix low z (all i B ib z zh)

variable {t : Dj_collapse_m k R η L a W N j Ξ} (lift : Dj_layer_lift_d t A)
  (old : Ra_cut_d V W R) (inc : M.MemberSubset W T) (et : M.MemberSubset η θ)
  (ce : Oc_club_d θ E) (fix : ∀ z, M.mem z E → Rd_entry_d z z t.g)
  (tt : Rd_entry_d θ θ t.g) {s : Dj_site_m t} (x : Dj_val_m s)

include lift old inc et ce fix tt

theoremₛ Dj_layer_lift_d.decision_l (low : M.MemberSubset x.val θ) :
    ∃ H, Oc_club_d θ H ∧ ∀ z, M.mem z H → (M.mem z x.val ↔ M.mem x.val A) := by
  have fn := (s.win.functions _ x.member).mono_target_l inc
  obtain_dep ⟨D,cd,read⟩ := st.club_rows_l C hw wt reg club cut (et s.v s.low) fn
  obtain_dep ⟨H,ch,meet⟩ := oc_inter_club_l I Z hw wt reg cd ce
  refine ⟨H,ch,?_⟩
  intro z zh
  obtain ⟨zd,ze⟩ := (meet z).mp zh
  obtain_dep ⟨g,gw,out,con⟩ := t.constant_l Z s (fix z ze)
  let y : Dj_val_m s := ⟨g,z,gw,out⟩
  have test := s.win.inter_l Z (lift.mark s x) (x.subset_l Z tt)
  have both := s.win.inter_l Z test (y.member_l Z x)
  obtain_dep ⟨i,iv,⟨mark,sub⟩,mem⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) both
  obtain_dep ⟨u,uw,iu⟩ := x.row_l iv
  exact (mem z u (con i iv) iu).symm.trans ((read iu ((sub u iu).mpr low) z zd).trans
    (((ra_cut_iff_l.mp old u).trans (and_iff_right uw)).symm.trans (mark u iu)))

end YesMetaZFC.SetTheory.InnerModel
