import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessForceReflection

/-! # 带实数参数的见证在原条件下逐锥稠密 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 一个已准备条件的迹检验适用于一般加强档案的真实末行。 -/
theorem Co_prepared_q_d.trace_archive_l {ω Ω A z X p₀ s x p r : M.Domain} {v : Fin 29 → M.Domain}
    (Q : Co_prepared_q_d CM ω Ω A z X p₀ s x v) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (code : Rt_tuple_d (fun i : Fin 3 => [Q.D,Q.J.val,Q.a.val].get i) p)
    (S : Co_pmax_condition_d Z ω Ω z r) {t : Fin 19 → M.Domain}
    (arc : Cl_chain_archive_d ω z Q.c Q.k.val Q.J.val Q.a.val r t) :
    ∃ B, M.mem B (t 12) ∧ Rd_entry_d Q.A₀ B (t 14) ∧
      ∀ a, M.mem a B ↔ M.mem a A ∧ M.mem a (t 12) := by
  obtain_dep ⟨_,row⟩ := (Q.condition_l CM code).row_l Z wf hw
  obtain_dep ⟨own,_,_,_,hist,_,tip,tr,src,last,_,_⟩ :=
    cl_chain_archive_read_l Z hw (Q.condition_l CM code) S row arc
  obtain_dep ⟨e,he⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,he.1⟩
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z (hΩ.isCardinal Z I)
  have hα := Prep.h_ordinal_lt_of_mem_l CM (hΩ.isCardinal Z I) hH hist.diagram.order.ordinal
    ((hH _).mpr (ZF.hmem_of_transitive_l I Z S.transitive (own 1) wΩ S.count))
  exact Q.trace_history_l CM hw (fun i hi => .inr (hΩ.1.transitive _ hα _ hi)) hist.diagram hist.linear
    hist.first hist.steps hist.limits tip tr src last

/-- 在任意给定锥内取得地面严格加强。原根的末像与加强根的末像在同一复合档案中相合。 -/
theorem cl_witness_dense_l {ω Ω Λ A V W τ Y W' ρ B R b z p r x : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (S : Co_pmax_condition_d Z ω Ω z r)
    (below : p = r ∨ Co_pmax_lt_d Z P S) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (tn : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,d.Q,d.F,d.Tpos].get i) (tn i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨tn,fun _ => B⟩ b) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Co_pmax_lt_d Z S Q ∧ Co_pmax_lt_d Z P Q ∧
      ∃ t A₀, Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q t ∧
        M.mem A₀ Q.D ∧ (∀ a, M.mem a A₀ ↔ M.mem a A ∧ M.mem a Q.D) ∧
        Co_witness_in_d K ψ Q.D Q.k.val (t 14) Q.J.val A₀ x ∧
        ∀ {s} (_U : Co_pmax_condition_d Z ω Ω z s) {u : Fin 19 → M.Domain},
          Cl_chain_archive_d ω z Q.c Q.k.val Q.J.val Q.a.val s u →
          ∃ A₁, M.mem A₁ (u 12) ∧ Rd_entry_d A₀ A₁ (u 14) ∧
            ∀ a, M.mem a A₁ ↔ M.mem a A ∧ M.mem a (u 12) := by
  obtain ⟨S₀,pair⟩ := KP.kprod_exists_l K ω ω
  obtain_dep ⟨L,letters⟩ := KP.kprod_exists_l K ω S₀
  obtain_dep ⟨C,codes⟩ := scode_exists_l I Z hw
  have extend {a y} (U : Co_pmax_condition_d Z ω Ω z a) (yU : M.mem y U.D) :
      ∃ (q s a₁ : M.Domain) (v : Fin 29 → M.Domain) (X p₀ : M.Domain)
        (Q : Co_prepared_q_d CM ω Ω A z X p₀ s a₁ v),
        ∃ (code : Rt_tuple_d (fun i : Fin 3 => [Q.D,Q.J.val,Q.a.val].get i) q) (j : M.Domain),
          Kh_counted_in_d Q.D ω a ∧ Co_strength_at_d Z U (Q.condition_l CM code) j ∧
          Co_witness_in_d K ψ Q.D Q.k.val j Q.J.val Q.A₀ y := by
    let v := co_rw_source_l ω z a y U.c U.k.val U.J.val U.a.val S₀ L C
    have small := co_rw_source_hc_l CM hw hΩ zero U yU pair letters codes
    have put := co_witness_forced_reflect_l CM d wf hw hΩ zero U yU ψ pair letters codes
      rank bV rV oβ pow size τβ prod pow' size' ρβ O hb tn names forces
    obtain_dep ⟨w,cert⟩ := (co_witness_reflect_iff_l CM wf hw hΩ ψ v rfl zero small pair letters codes).mp put
    exact co_witness_ground_prepare_l CM d wf hw hΩ zero U yU pair letters codes ψ cert
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  rcases below with rfl | pr
  · obtain_dep ⟨q,_,_,_,_,_,Q,code,j,count,at₀,mark⟩ := extend P xP
    let Q' := Q.condition_l CM code
    have pq : Co_pmax_lt_d Z P Q' := ⟨count,(co_strength_at_iff_l Z P Q').mpr ⟨j,at₀⟩⟩
    obtain_dep ⟨t,arc,_⟩ := cl_strength_archive_l CM wf hw zero P Q' pq
    have eq := cl_chain_archive_arrow_l CM wf hw zero P Q' root at₀ arc
    exact_pack ⟨q,Q',(cl_strength_code_iff_l Z P S Q' Q').mp pq,pq,t,Q.A₀,arc,Q.A_mem,Q.A_trace,eq.symm ▸ mark,
      fun {_} U {u} hu => Q.trace_archive_l CM wf hw hΩ code U (t := u) hu⟩
  obtain_dep ⟨v,av,_⟩ := cl_strength_archive_l CM wf hw zero P S pr
  obtain_dep ⟨own,_,_,_,hist,tip,rd,tr,sm,zr,_,_⟩ := cl_chain_archive_read_l Z hw P S root av
  have f := hist.diagram.elementary z S.k.val (v 14) P.c P.D P.R (v 11) (v 12) (v 13) zr hist.first rd P.src.1 sm.1
  obtain_dep ⟨x',x'Y,xx⟩ := f.1.1.2.2 x xP
  obtain_dep ⟨q,_,_,_,_,_,Q,code,j,count,at₀,mark⟩ := extend S (S.transitive (v 12) (own 12) x' x'Y)
  let Q' := Q.condition_l CM code
  have rq : Co_pmax_lt_d Z S Q' := ⟨count,(co_strength_at_iff_l Z S Q').mpr ⟨j,at₀⟩⟩
  have pq := co_pmax_lt_trans_l CM wf hw zero P S Q' pr rq
  obtain_dep ⟨_,srow⟩ := S.row_l Z wf hw
  obtain_dep ⟨u,au,_⟩ := cl_strength_archive_l CM wf hw zero S Q' rq
  obtain_dep ⟨w,aw,_⟩ := cl_strength_archive_l CM wf hw zero P Q' pq
  obtain_dep ⟨⟨t,rt,restrict⟩,_,_⟩ := cl_chain_archive_join_l CM wf hw zero P S Q' root srow pr rq av au aw
  obtain_dep ⟨_,_,_,_,wh,_,_,_,_,zw,_,_⟩ := cl_chain_archive_read_l Z hw P Q' root aw
  have before := ((cl_chain_archive_prefix_l CM wf hw zero P S Q' root pr rq av aw _ tip.predecessor_mem).arrows z
    (hist.diagram.order.forward _ _ (hist.diagram.map_bound_l Z zr)) _).mp zr
  have eq := cl_chain_archive_arrow_l CM wf hw zero S Q' srow at₀ au
  obtain_dep ⟨a,y,D,g,aQ,yQ,dQ,gQ,xy,trans,yd,inj,matrix⟩ := mark
  have image := wh.diagram.comp z S.k.val Q'.k.val (v 14) t (w 14) before rt zw x x' a xx
    ((restrict x' a).mpr ⟨x'Y,eq.symm ▸ xy⟩)
  exact_pack ⟨q,Q',rq,pq,w,Q.A₀,aw,Q.A_mem,Q.A_trace,⟨a,y,D,g,aQ,yQ,dQ,gQ,image,trans,yd,inj,matrix⟩,
    fun {_} U {u} hu => Q.trace_archive_l CM wf hw hΩ code U (t := u) hu⟩

end YesMetaZFC.SetTheory.Pmax
