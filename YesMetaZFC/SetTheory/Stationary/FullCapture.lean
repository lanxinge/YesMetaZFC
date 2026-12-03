import YesMetaZFC.SetTheory.Stationary.FullCaptureChain
import YesMetaZFC.SetTheory.Stationary.FullClubTable
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # Woodin 高度下全塔的同时有界捕获 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u

section Syntax
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fsp_point_d / fsp_point_m (a E x) in M using I :=
  ⟪(∃ t ∈ a, Ch_hit_d(a,x,t)) ∧
    (∀ n ∈ x, ∀ e, Formula.satisfies_orderedPairMem_iff(n,e,E) → Ch_capture_d(e,x))⟫

end Syntax

variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 在任意原条件下，用一个共同的秩界同时捕获所有出现在平稳点中的低下标。 -/
theorem ft_woodin_capture_l {ω δ V A J a b : M.Domain} (hw : M.IsOmega ω) (hd : Woodin_d I δ)
    (rank : V_d I δ V) (ha : Ft_cond_d I ω V a) (hb : M.mem b V)
    (fn : M.IsSetFunctionFromTo I A δ J) (tasks : ∀ n D, Rd_entry_d n D A → Ft_predense_d I ω V D) :
    ∃ κ K c E U, M.mem κ δ ∧ V_d I κ K ∧ M.mem b K ∧ Ft_cond_d I ω V c ∧ Ft_le_d c a ∧
      M.IsUnionOf U c ∧ M.MemberSubset K U ∧ M.IsSetFunctionFromTo I E κ U ∧
      ∀ n D e, Rd_entry_d n D A → Rd_entry_d n e E → Sp_inter_d D K e ∧
        ∀ x, M.mem x c → M.mem n x → Ch_capture_d e x := by
  let kp := ZF.modelsKP Z
  have ⟨_,_,_,_,regδ,_,_,_⟩ := hd
  have limδ := regδ.isLimitOrdinal
  obtain ⟨p,pair⟩ := KP.exists_pair kp a b
  obtain ⟨κ,K,U,T,C,Q,B,κδ,mκ,rK,pK,pow,space,prod,bf,table⟩ :=
    ft_woodin_club_table_l zC hw hd rank (ZF.v_doubleton_mem_l Z I limδ rank ha.1 hb pair) fn tasks
  have aK := v_transitive_l I rK p pK a ((pair a).mpr (.inl rfl))
  have bK := v_transitive_l I rK p pK b ((pair b).mpr (.inr rfl))
  have regκ := mκ.regular_l I Z
  have strong := mκ.strong_limit_l I zC
  have wκ : M.mem ω κ := by
    obtain ⟨_,w,_,ho,above,_,_,_⟩ := mκ
    have eq := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
    exact eq ▸ above
  obtain ⟨l,r,lf,rf,coords⟩ := cl_pair_maps_l Z prod
  obtain ⟨E,ef,er⟩ := ZF.fseq_compose_l I Z lf bf
  obtain ⟨F,ff,fr⟩ := ZF.fseq_compose_l I Z rf bf
  have read n D e f (nd : Rd_entry_d n D A) (ne : Rd_entry_d n e E) (nf : Rd_entry_d n f F) :
      Sp_inter_d D K e ∧ M.IsSetFunctionFromTo I f T U ∧
      ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Fsp_extend_d I ω κ K U e X := by
    obtain ⟨q,_,nq⟩ := bf.2.2 n (ef.input_mem_of_pairMember ne)
    obtain ⟨e',f',pair,cut,cf,good⟩ := table n D q nd nq
    obtain ⟨qe,qf⟩ := coords q e' f' (bf.output_mem_of_pairMember nq) pair
    have eq := ef.1.2 n e' e ((er.2 n e').mpr ⟨q,nq,qe⟩) ne
    have fq := ff.1.2 n f' f ((fr.2 n f').mpr ⟨q,nq,qf⟩) nf
    subst e' f'
    exact ⟨cut,cf,good⟩
  have ready n e f (ne : Rd_entry_d n e E) (nf : Rd_entry_d n f F) :
      M.IsSetFunctionFromTo I f T U ∧ M.MemberSubset e K ∧
      ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Fsp_extend_d I ω κ K U e X := by
    obtain ⟨D,_,nd⟩ := fn.2.2 n (limδ.1.transitive κ κδ n (ef.input_mem_of_pairMember ne))
    obtain ⟨cut,cf,good⟩ := read n D e f nd ne nf
    exact ⟨cf,fun x xe => ((cut x).mp xe).1,good⟩
  have trK := v_transitive_l I rK
  have ku : M.MemberSubset K U := fun x hx => (pow x).mpr (trK x hx)
  obtain ⟨l₀,R₀,model₀,rel₀⟩ := smdl_membership_l I Z ⟨K,(pow K).mpr (fun _ h => h)⟩
  obtain ⟨u,C₀,Q₀,L,S,G,skolem⟩ := ssk_exists_l I zC hw l₀ model₀.2.1
  obtain ⟨_,Xa,Ta,ua,statA⟩ := ha
  have xaK := ft_support_mem_l I Z rK aK ua
  obtain ⟨β,W,βκ,rW,xaW⟩ := (ZF.v_limit_mem_l I Z rK regκ.isLimitOrdinal.2.2 Xa).mp xaK
  obtain ⟨ν,νκ,j,ji⟩ := ZFC.inaccessible_level_small_l I zC hw wκ regκ strong βκ rW
  obtain ⟨μ,μκ,inf,⟨g,gi⟩,_⟩ := ZF.common_cardinal_l I Z regκ.isCardinal.1 wκ νκ νκ
  have small y (ya : M.mem y a) : M.CardinalLessOrEqual I y μ := by
    obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z I (fun x hx => v_transitive_l I rW Xa xaW x (statA.2.1 y ya x hx))
    obtain ⟨i,ii⟩ := ZF.exists_compositionInjection Z I hi ji
    exact ZF.exists_compositionInjection Z I ii gi
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => a),fun _ => a⟩
  let φ : UnarySchema 2 := {code := closedₛ (fsp_point_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)}
  have sat x : φ.denote ρ x ↔ Fsp_point_d I a E x := readₛ fsp_point_sat_l I ..
  obtain ⟨c,sep⟩ := ZF.separation_exists_d Z φ ρ P
  have law x : M.mem x c ↔ M.MemberSubset x U ∧ Fsp_point_d I a E x := (sep x).trans (and_congr (power x) (sat x))
  have meets f (hf : M.IsSetFunctionFromTo I f T U) : ∃ x, M.mem x c ∧ Fs_closed_d I ω f x := by
    let b₀ : Fin 7 → M.Domain := fun i => [ω,κ,K,E,F,L,G].get i
    let t : Fin 2 → M.Domain := Fin.cases Xa (fun _ => f)
    let p : Fin (7+2) → M.Domain := Fin.addCases b₀ t
    obtain ⟨B,finite,params⟩ := ZF.finite_params_l I Z hw p
    have inB i : M.mem (p i) B := (params (p i)).mpr ⟨i,rfl⟩
    have core i : M.mem (b₀ i) B := by simpa only [p,Fin.addCases_left] using inB (Fin.castAdd 2 i)
    have tail i : M.mem (t i) B := by simpa only [p,Fin.addCases_right] using inB (Fin.natAdd 7 i)
    have aB : M.mem Xa B := tail 0
    have fB : M.mem f B := tail (Fin.succ 0)
    obtain ⟨χ,H,reg,above,hered,bH⟩ := ZFC.h_cover_l I zC hw B
    have ht := ZF.h_transitive_l I Z hered
    obtain ⟨m,R,model,rel⟩ := smdl_membership_l I Z ⟨ω,ht B bH ω (core 0)⟩
    obtain ⟨X,d,B',sub,elem,bX,count,t,ta,trace₀⟩ := mh_stationary_initial_l I zC hw inf model
      (ht B bH) (ZF.finite_countable_l I Z hw finite) (ht Xa (ht B bH Xa aB)) small statA
    obtain ⟨Y,⟨m',R',e,B'',my,sy,ey⟩,keep,captures⟩ := fsp_fixed_capture_l zC hw regκ wκ rK pow
      ⟨model₀,rel₀⟩ skolem ef ff ready reg above hered ⟨m,R,d,B',⟨model,rel⟩,sub,elem⟩ ⟨μ,μκ,count⟩
      (fun i => bX _ (core i))
    obtain ⟨x,trace⟩ := sp_inter_exists_l kp U Y
    have old : Sp_inter_d Xa x t := fun v => (trace₀ v).trans
      ⟨fun ⟨vx,va⟩ => ⟨(trace v).mpr ⟨keep.1 v vx,ku v (trK Xa xaK v va)⟩,va⟩,
        fun ⟨vx,va⟩ => ⟨(keep.2 Xa xaK (bX Xa aB) v va).mp ((trace v).mp vx).1,va⟩⟩
    have hit n (hn : M.mem n x) e (ne : Rd_entry_d n e E) : Ch_capture_d e x := by
      obtain ⟨s,se,sy,t,ts,hit⟩ := captures n e ((trace n).mp hn).1 ne
      obtain ⟨f,_,nf⟩ := ff.2.2 n (ef.input_mem_of_pairMember ne)
      have sK := (ready n e f ne nf).2.1 s se
      exact ⟨s,se,(trace s).mpr ⟨sy,ku s sK⟩,t,ts,fun v hv =>
        (trace v).mpr ⟨hit.1 v hv,ku v (trK t (trK s sK t ts) v hv)⟩,hit.2.1,
        fun z hz v hv vx => hit.2.2 z hz v hv ((trace v).mp vx).1⟩
    exact ⟨x,(law x).mpr ⟨fun y hy => ((trace y).mp hy).2,⟨t,ta,ch_hit_of_trace_l ua old⟩,hit⟩,
      mh_trace_closed_l zC hw reg above hered my sy ey (keep.1 f (bX f fB)) (fn0_of_function_l kp hf) trace⟩
  obtain ⟨f,cf,_⟩ := ZF.exists_constantFunction Z I (source := T) ((pow K).mpr (fun _ h => h))
  obtain ⟨x,xc,_⟩ := meets f cf
  have stat : Fs_stationary_d I ω U T c := ⟨space,fun x hx => ((law x).mp hx).1,⟨x,xc⟩,meets⟩
  have uc := stat.union_l I Z hw
  have uV := v_power_mem_l I rank limδ (ZF.v_mem_l I Z rK rank κδ) pow
  have cV := v_subset_mem_l I rank (v_power_mem_l I rank limδ uV power)
    (fun x hx => (power x).mpr ((law x).mp hx).1)
  have ca : Ft_le_d c a := ⟨U,Xa,uc,ua,fun v hv => ku v (trK Xa xaK v hv),fun x hx => by
    obtain ⟨t,ta,hit⟩ := ((law x).mp hx).2.1
    exact ⟨t,ta,fun v => ⟨fun hv => ⟨hit.1 v hv,(ua v).mpr (hit.2.1 v hv)⟩,fun ⟨vx,vu⟩ => by
      obtain ⟨z,za,vz⟩ := (ua v).mp vu
      exact hit.2.2 z za v vz vx⟩⟩⟩
  exact ⟨κ,K,c,E,U,κδ,rK,bK,⟨cV,U,T,uc,stat⟩,ca,uc,ku,ef,fun n D e nd ne => by
    obtain ⟨f,_,nf⟩ := ff.2.2 n (ef.input_mem_of_pairMember ne)
    exact ⟨(read n D e f nd ne nf).1,fun x xc hn => ((law x).mp xc).2.2 n hn e ne⟩⟩

end YesMetaZFC.SetTheory.Stationary
