import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpCanonicalClub
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpClub
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledHistory

/-! # 同一原根的临界点配对及限制后的平稳调度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Ideal Stationary Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

variable (z : M.Models ZF) in
private set_predicate Cl_sched_inter_d / cl_sched_inter_m (i A S D) in M using z.1 :=
  ⟪∃ B, rd_entry0_sat_l(i,B,S) ∧ ∀ x, x ∈ A ↔ x ∈ B ∧ x ∈ D⟫

/-- 一次实际函数收集把每片 Ulam 平稳集和同一个俱乐部相交，保留全任务域。 -/
theorem cl_ulam_restrict_l {ω Ω J D : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω J) (club : Oc_club_d Ω D) :
    ∃ L P S, M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf P Ω ∧ Fn0_d L P S ∧
      (∀ i A, Rd_entry_d i A S → Oc_stationary_d Ω A ∧ M.MemberSubset A D) ∧
      ∀ i j A B, Rd_entry_d i A S → Rd_entry_d j B S → i ≠ j → ∀ x, M.mem x A → ¬ M.mem x B := by
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  obtain ⟨L,P,F,prod,pow,fn,stat,dis⟩ := co_ulam_schedule_l CM hw wΩ hΩ ns
  let φ : BinarySchema 2 := {code := closedₛ cl_sched_inter_m (.bound 1) .newest (.bound 2) (.bound 3)}
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => D),fun _ => D⟩
  have sat i A : φ.denote ρ i A ↔ Cl_sched_inter_d i A F D := readₛ cl_sched_inter_sat_l Z ((ρ.push i).push A) ..
  obtain ⟨S,sf,sread⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := L) (target := P)
    (fun i hi => by
      obtain ⟨B,_,iB⟩ := fn.2.1 i hi
      obtain ⟨A,hA⟩ := KP.intersection_exists_d K B D
      exact ⟨A,(sat i A).mpr ⟨B,iB,hA⟩⟩)
    (fun i _ A B hA hB => by
      obtain ⟨X,ix,hx⟩ := (sat i A).mp hA
      obtain ⟨Y,iy,hy⟩ := (sat i B).mp hB
      have eq := (fn0_function_l K fn).1.2 i X Y ix iy
      exact Z.1.eq_of_same_members A B (fun x => (hx x).trans ((eq.symm ▸ hy) x).symm))
    (fun i A _ hA => by
      obtain ⟨B,iB,hB⟩ := (sat i A).mp hA
      exact (pow A).mpr (fun x hx => (stat i B iB).1 x ((hB x).mp hx).1))
  have read i A (ia : Rd_entry_d i A S) := (sat i A).mp ((sread i A).mp ia).2
  refine ⟨L,P,S,prod,pow,fn0_of_function_l K sf,?_,?_⟩
  · intro i A ia
    obtain ⟨B,iB,hA⟩ := read i A ia
    have st := stat i B iB
    refine ⟨⟨fun x hx => st.1 x ((hA x).mp hx).1,?_⟩,fun x hx => ((hA x).mp hx).2⟩
    intro E ec
    obtain ⟨H,hc,hr⟩ := oc_inter_club_l I Z hw wΩ reg club ec
    obtain ⟨x,hx,hh⟩ := st.2 H hc
    exact ⟨x,(hA x).mpr ⟨hx,((hr x).mp hh).1⟩,((hr x).mp hh).2⟩
  · intro i j A B ia jb ne x xA xB
    obtain ⟨U,iu,readA⟩ := read i A ia
    obtain ⟨W,jw,readB⟩ := read j B jb
    exact dis i j U W iu jw ne x ((readA x).mp xA).1 ((readB x).mp xB).1

/-- 原根、(E1) 的规范双射和两个调度集来自同一个实际不可分辨元枚举。
    后继阶段的旧伙伴由实际逆函数唯一读出。 -/
theorem cl_root_paired_schedule_l {ω Ω z c X R κ J P m NS : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (meas : Measurable_d I m) (ns : Ns_ideal_d Ω NS)
    (root : Co_row_d Z ω c X R κ J P) (size : M.CardinalLessOrEqual I X ω)
    (iter : Co_iterable_d Z ω Ω z c κ J) :
    ∃ x B S Δ j C γ π D E F g L W A,
      Rc_read_d I ω x c ∧ Cr_long_d CM ω B (fun a => M.mem a Δ) ∧
      M.IsNormalOrdinalSequence I j m ∧ M.IsOrdinal γ ∧ M.IsSetBijectionFromTo I π Ω γ ∧
      Oc_club_d Ω C ∧ Oc_club_d Ω D ∧ Cl_e1_club_d Ω C γ π ∧
      (∀ a, M.mem a D ↔ M.mem a Ω ∧ Oc_acc_d C a) ∧
      M.IsSetBijectionFromTo I F D E ∧ M.IsSetBijectionFromTo I g E D ∧
      (∀ a b, Rd_entry_d a b F ↔ Rd_entry_d b a g) ∧
      (∀ a b, Rd_entry_d a b F ↔ M.mem a D ∧ Cl_ind_next_d C a b) ∧
      (∀ b, M.mem b E → ¬ M.mem b D) ∧
      M.MemberSubset D C ∧ M.MemberSubset E C ∧
      (∀ a, M.mem a C → Cl_root_point_d CM ω z c κ J S a) ∧
      M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf W Ω ∧ Fn0_d L W A ∧
      (∀ i U, Rd_entry_d i U A → Oc_stationary_d Ω U ∧ M.MemberSubset U D) ∧
      ∀ i j U V, Rd_entry_d i U A → Rd_entry_d j V A → i ≠ j → ∀ a, M.mem a U → ¬ M.mem a V := by
  obtain ⟨x,B,S,code,single,tc,smallS⟩ := cl_root_real_seed_l CM hw root.transitive root.model.1 size
  obtain ⟨Δ,K₀,j,θ,γ,π,C,long,_,jb,normal,kclub,ΩΩ,succ,θγ,Ωγ,πb,club,Cread,e1,levels⟩ :=
    cl_real_canonical_club_l CM wf hw hΩ (rc_read_binary_l Z code) single tc meas
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  obtain ⟨f,ff,fr⟩ := cl_ind_next_graph_l Z hΩ.1 club
  obtain ⟨D,dc,dr,dC,apart⟩ := cl_ind_schedule_club_l Z hw wΩ reg club ff (fun i a h => ((fr i a).mp h).2)
  obtain ⟨F,fs⟩ := ZF.exists_restriction Z I f D
  have Ff := fs.isSetFunctionFromTo (fn0_function_l K ff) dc.1.1
  obtain ⟨E,er⟩ := ZF.exists_range_of_setFunction Z I Ff.1 Ff.2.1
  have pair a b : Rd_entry_d a b F ↔ M.mem a D ∧ Cl_ind_next_d C a b := by
    exact (fs.2 a b).trans (and_congr_right fun ha => (fr a b).trans (and_iff_right (dc.1.1 a ha)))
  have inj a d b (ab : Rd_entry_d a b F) (db : Rd_entry_d d b F) : a = d := by
    obtain ⟨ad,h⟩ := (pair a b).mp ab
    obtain ⟨dd,k⟩ := (pair d b).mp db
    rcases hΩ.1.wellOrder.linear.compare a (dc.1.1 a ad) d (dc.1.1 d dd) with eq | ad | da
    · exact Z.1.eq_of_same_members a d eq
    · exact (h.2.2 d k.2.1 (dC d dd) ad).elim
    · exact (k.2.2 a h.2.1 (dC a ((pair a b).mp ab).1) da).elim
  have fb : M.IsSetBijectionFromTo I F D E :=
    ⟨⟨⟨Ff.1,Ff.2.1,fun a ha => (Ff.2.2 a ha).imp fun b hb => ⟨(er b).mpr ⟨a,hb.2⟩,hb.2⟩⟩,inj⟩,
      fun b hb => ((er b).mp hb).imp fun a ab => ⟨Ff.input_mem_of_pairMember ab,ab⟩⟩
  obtain ⟨g,gb,gs⟩ := ZF.exists_inverseBijectionWithPairs Z I fb
  obtain ⟨L,W,A,prod,pow,af,stat,dis⟩ := cl_ulam_restrict_l CM hw hΩ ns dc
  have oγ := normal.1.1.2 θ (jb.1.1.input_mem_of_pairMember θγ) γ θγ
  refine ⟨x,B,S,Δ,j,C,γ,π,D,E,F,g,L,W,A,code,long,normal,oγ,πb,club,dc,e1,dr,fb,gb,fun a b => (gs b a).symm,pair,?_,dC,?_,?_,
    prod,pow,af,stat,dis⟩
  · intro b be
    obtain ⟨a,ad,ab⟩ := fb.2 b be
    exact apart a b ad ((fs.2 a b).mp ab).2
  · intro b be
    obtain ⟨a,_,ab⟩ := fb.2 b be
    exact ((pair a b).mp ab).2.1
  · intro a ha
    obtain ⟨Y,lev,cut,ny,native⟩ := levels a ((Cread a).mp ha).1
    exact cl_root_point_l CM wf hw hΩ zero root iter code tc.1 (tc.1 B tc.2.1 x ((single x).mpr rfl)) smallS
      (club.1.1 a ha) lev cut native

end YesMetaZFC.SetTheory.Pmax
