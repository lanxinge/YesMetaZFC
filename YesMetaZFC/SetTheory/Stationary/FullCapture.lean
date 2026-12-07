import YesMetaZFC.SetTheory.Stationary.FullSemiProperReflection
import YesMetaZFC.SetTheory.Stationary.FullCaptureChain
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import YesMetaZFC.SetTheory.CumulativeOmega

section _merged_0_FullClubTable
/-! # 全塔截迹与闭包函数的实际表 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 将所有截迹及其避免函数选成同一张内部表，供大壳整体携带。 -/
theorem ft_woodin_club_table_l {ω δ V A J a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (fn : M.IsSetFunctionFromTo I A δ J)
    (tasks : ∀ n D, M.PairMember I n D A → Ft_predense_d I ω V D) :
    ∃ κ K U T C Q H, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      M.IsPowerSetOf U K ∧ Fseq_space_d I ω U T ∧ M.IsCartesianProduct I Q U C ∧ M.IsSetFunctionFromTo I H κ Q ∧
      ∀ n D p, M.PairMember I n D A → M.PairMember I n p H →
        ∃ E F, KPair_d M p E F ∧ Sp_inter_d D K E ∧ M.IsSetFunctionFromTo I F T U ∧
          ∀ Z, Bh_elem_d I ω U Z → Fsp_small_d I κ Z → M.mem κ Z → M.mem E Z →
            Fs_closed_d I ω F Z → Fsp_extend_d I ω κ K U E Z := by
  obtain_dep ⟨κ,K,hκ,meas,rankK,haK,reflect⟩ :=
    ft_woodin_semiproper_l hZFC hω hd rank ha fn tasks
  obtain_dep ⟨_,_,_,_,reg,_,_,_⟩ := hd
  obtain_dep ⟨U,pow⟩ := ZF.exists_powerSet Z₀ K
  obtain_dep ⟨T,fs⟩ := ZF.fseq_space_exists_l I Z₀ hω U
  obtain_dep ⟨B,hB⟩ := ZF.exists_functionSpace Z₀ I T U
  obtain_dep ⟨Q,hQ⟩ := ZF.exists_cartesianProduct Z₀ I U B
  let ρ : Env M 6 :=
    ⟨Fin.cases A (Fin.cases T (Fin.cases U (Fin.cases K (Fin.cases κ (fun _ => ω))))),fun _ => A⟩
  let φ : BinarySchema 6 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 4) (.bound 2) (.bound 5))
        (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
          (.conj (sp_inter_m (.bound 2) (.bound 8) (.bound 1))
            (.conj (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 6) (.bound 7))
              (.forallE (.imp
                (fsp_bad_m (𝒞 := kpair_convention_l) (.bound 11) (.bound 10)
                  (.bound 9) (.bound 8) (.bound 2) .newest)
                (.neg (fs_closed_m (𝒞 := kpair_convention_l) (.bound 11) (.bound 1) .newest)))))))))) }
  have read n p : φ.denote ρ n p ↔ ∃ D E F, M.PairMember I n D A ∧
      KPair_d M p E F ∧ Sp_inter_d D K E ∧ M.IsSetFunctionFromTo I F T U ∧
      ∀ Z, Fsp_bad_d I ω κ K U E Z → ¬ Fs_closed_d I ω F Z := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, kpair0_sat_l Z₀.1, sp_inter_sat_l,
      Formula.satisfies_isFunctionFromTo_iff I Z₀.1, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_neg_iff, fsp_bad_sat_l I Z₀.1, fs_closed_sat_l I Z₀.1]
    rfl
  obtain_dep ⟨H,hH,spec⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := κ) (Y := Q) (by
    intro n hn
    obtain_dep ⟨D,_,hD⟩ := fn.2.2 n (reg.isLimitOrdinal.1.transitive κ hκ n hn)
    obtain_dep ⟨U',E,S,F,hE,pow',hS,hF,good⟩ := reflect n D hn hD
    have eq := Z₀.1.eq_of_same_members U' U (fun x => (pow' x).trans (pow x).symm)
    subst U'
    have eq := Z₀.1.eq_of_same_members S T (fun x => (hS x).trans (fs x).symm)
    subst S
    obtain_dep ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z₀)).total E F
    have he := (pow E).mpr (fun x hx => ((hE x).mp hx).1)
    exact ⟨p,(hQ p).mpr ⟨E,he,F,(hB F).mpr hF,hp⟩,
      (read n p).mpr ⟨D,E,F,hD,hp,hE,hF,fun Z hZ cl => hZ.2.2.2.2 (good Z hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 cl)⟩⟩)
  refine_pack ⟨κ,K,U,T,B,Q,H,hκ,meas,rankK,haK,pow,fs,hQ,hH,fun n D p hD hp => ?_⟩
  obtain_dep ⟨D',E,F,hD',pair,inter,club,avoid⟩ := (read n p).mp (spec n p hp)
  have eq := fn.1.2 n D D' hD hD'
  subst D'
  exact_pack ⟨E,F,pair,inter,club,fun Z elem small hk he closed =>
    Classical.byContradiction fun no => avoid Z ⟨elem,small,hk,he,no⟩ closed⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullClubTable

section _merged_1_FullCapture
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
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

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
  obtain_dep ⟨p,pair⟩ := KP.exists_pair kp a b
  obtain_dep ⟨κ,K,U,T,C,Q,B,κδ,mκ,rK,pK,pow,space,prod,bf,table⟩ :=
    ft_woodin_club_table_l zC hw hd rank (ZF.v_doubleton_mem_l Z I limδ rank ha.1 hb pair) fn tasks
  have aK := v_transitive_l I rK p pK a ((pair a).mpr (.inl rfl))
  have bK := v_transitive_l I rK p pK b ((pair b).mpr (.inr rfl))
  have regκ := mκ.regular_l I Z
  have strong := mκ.strong_limit_l I zC
  have wκ : M.mem ω κ := by
    obtain_dep ⟨_,w,_,ho,above,_,_,_⟩ := mκ
    have eq := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
    exact eq ▸ above
  obtain_dep ⟨l,r,lf,rf,coords⟩ := cl_pair_maps_l Z prod
  obtain_dep ⟨E,ef,er⟩ := ZF.fseq_compose_l I Z lf bf
  obtain_dep ⟨F,ff,fr⟩ := ZF.fseq_compose_l I Z rf bf
  have read n D e f (nd : Rd_entry_d n D A) (ne : Rd_entry_d n e E) (nf : Rd_entry_d n f F) :
      Sp_inter_d D K e ∧ M.IsSetFunctionFromTo I f T U ∧
      ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Fsp_extend_d I ω κ K U e X := by
    obtain_dep ⟨q,_,nq⟩ := bf.2.2 n (ef.input_mem_of_pairMember ne)
    obtain_dep ⟨e',f',pair,cut,cf,good⟩ := table n D q nd nq
    obtain_dep ⟨qe,qf⟩ := coords q e' f' (bf.output_mem_of_pairMember nq) pair
    have eq := ef.1.2 n e' e ((er.2 n e').mpr ⟨q,nq,qe⟩) ne
    have fq := ff.1.2 n f' f ((fr.2 n f').mpr ⟨q,nq,qf⟩) nf
    subst e' f'
    exact ⟨cut,cf,good⟩
  have ready n e f (ne : Rd_entry_d n e E) (nf : Rd_entry_d n f F) :
      M.IsSetFunctionFromTo I f T U ∧ M.MemberSubset e K ∧
      ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Fsp_extend_d I ω κ K U e X := by
    obtain_dep ⟨D,_,nd⟩ := fn.2.2 n (limδ.1.transitive κ κδ n (ef.input_mem_of_pairMember ne))
    obtain_dep ⟨cut,cf,good⟩ := read n D e f nd ne nf
    exact ⟨cf,fun x xe => ((cut x).mp xe).1,good⟩
  have trK := v_transitive_l I rK
  have ku : M.MemberSubset K U := fun x hx => (pow x).mpr (trK x hx)
  obtain_dep ⟨l₀,R₀,model₀,rel₀⟩ := smdl_membership_l I Z ⟨K,(pow K).mpr (fun _ h => h)⟩
  obtain_dep ⟨u,C₀,Q₀,L,S,G,skolem⟩ := ssk_exists_l I zC hw l₀ model₀.2.1
  obtain_dep ⟨_,Xa,Ta,ua,statA⟩ := ha
  have xaK := ft_support_mem_l I Z rK aK ua
  obtain_dep ⟨β,W,βκ,rW,xaW⟩ := (ZF.v_limit_mem_l I Z rK regκ.isLimitOrdinal.2.2 Xa).mp xaK
  obtain_dep ⟨ν,νκ,j,ji⟩ := ZFC.inaccessible_level_small_l I zC hw wκ regκ strong βκ rW
  obtain_dep ⟨μ,μκ,inf,⟨g,gi⟩,_⟩ := ZF.common_cardinal_l I Z regκ.isCardinal.1 wκ νκ νκ
  have small y (ya : M.mem y a) : M.CardinalLessOrEqual I y μ := by
    obtain_dep ⟨h,hi⟩ := ZF.exists_inclusionInjection Z I (fun x hx => v_transitive_l I rW Xa xaW x (statA.2.1 y ya x hx))
    obtain_dep ⟨i,ii⟩ := ZF.exists_compositionInjection Z I hi ji
    exact ZF.exists_compositionInjection Z I ii gi
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z U
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => a),fun _ => a⟩
  let φ : UnarySchema 2 := {code := closedₛ (fsp_point_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)}
  have sat x : φ.denote ρ x ↔ Fsp_point_d I a E x := readₛ fsp_point_sat_l I ..
  obtain_dep ⟨c,sep⟩ := ZF.separation_exists_d Z φ ρ P
  have law x : M.mem x c ↔ M.MemberSubset x U ∧ Fsp_point_d I a E x := (sep x).trans (and_congr (power x) (sat x))
  have meets f (hf : M.IsSetFunctionFromTo I f T U) : ∃ x, M.mem x c ∧ Fs_closed_d I ω f x := by
    let b₀ : Fin 7 → M.Domain := fun i => [ω,κ,K,E,F,L,G].get i
    let t : Fin 2 → M.Domain := Fin.cases Xa (fun _ => f)
    let p : Fin (7+2) → M.Domain := Fin.addCases b₀ t
    obtain_dep ⟨B,finite,params⟩ := ZF.finite_params_l I Z hw p
    have inB i : M.mem (p i) B := (params (p i)).mpr ⟨i,rfl⟩
    have core i : M.mem (b₀ i) B := by simpa only [p,Fin.addCases_left] using inB (Fin.castAdd 2 i)
    have tail i : M.mem (t i) B := by simpa only [p,Fin.addCases_right] using inB (Fin.natAdd 7 i)
    have aB : M.mem Xa B := tail 0
    have fB : M.mem f B := tail (Fin.succ 0)
    obtain_dep ⟨χ,H,reg,above,hered,bH⟩ := ZFC.h_cover_l I zC hw B
    have ht := ZF.h_transitive_l I Z hered
    obtain_dep ⟨m,R,model,rel⟩ := smdl_membership_l I Z ⟨ω,ht B bH ω (core 0)⟩
    obtain_dep ⟨X,d,B',sub,elem,bX,count,t,ta,trace₀⟩ := mh_stationary_initial_l I zC hw inf model
      (ht B bH) (ZF.finite_countable_l I Z hw finite) (ht Xa (ht B bH Xa aB)) small statA
    obtain_dep ⟨Y,⟨m',R',e,B'',my,sy,ey⟩,keep,captures⟩ := fsp_fixed_capture_l zC hw regκ wκ rK pow
      ⟨model₀,rel₀⟩ skolem ef ff ready reg above hered ⟨m,R,d,B',⟨model,rel⟩,sub,elem⟩ ⟨μ,μκ,count⟩
      (fun i => bX _ (core i))
    obtain_dep ⟨x,trace⟩ := sp_inter_exists_l kp U Y
    have old : Sp_inter_d Xa x t := fun v => (trace₀ v).trans
      ⟨fun ⟨vx,va⟩ => ⟨(trace v).mpr ⟨keep.1 v vx,ku v (trK Xa xaK v va)⟩,va⟩,
        fun ⟨vx,va⟩ => ⟨(keep.2 Xa xaK (bX Xa aB) v va).mp ((trace v).mp vx).1,va⟩⟩
    have hit n (hn : M.mem n x) e (ne : Rd_entry_d n e E) : Ch_capture_d e x := by
      obtain_dep ⟨s,se,sy,t,ts,hit⟩ := captures n e ((trace n).mp hn).1 ne
      obtain_dep ⟨f,_,nf⟩ := ff.2.2 n (ef.input_mem_of_pairMember ne)
      have sK := (ready n e f ne nf).2.1 s se
      exact_pack ⟨s,se,(trace s).mpr ⟨sy,ku s sK⟩,t,ts,fun v hv =>
        (trace v).mpr ⟨hit.1 v hv,ku v (trK t (trK s sK t ts) v hv)⟩,hit.2.1,
        fun z hz v hv vx => hit.2.2 z hz v hv ((trace v).mp vx).1⟩
    exact ⟨x,(law x).mpr ⟨fun y hy => ((trace y).mp hy).2,⟨t,ta,ch_hit_of_trace_l ua old⟩,hit⟩,
      mh_trace_closed_l zC hw reg above hered my sy ey (keep.1 f (bX f fB)) (fn0_of_function_l kp hf) trace⟩
  obtain_dep ⟨f,cf,_⟩ := ZF.exists_constantFunction Z I (source := T) ((pow K).mpr (fun _ h => h))
  obtain_dep ⟨x,xc,_⟩ := meets f cf
  have stat : Fs_stationary_d I ω U T c := ⟨space,fun x hx => ((law x).mp hx).1,⟨x,xc⟩,meets⟩
  have uc := stat.union_l I Z hw
  have uV := v_power_mem_l I rank limδ (ZF.v_mem_l I Z rK rank κδ) pow
  have cV := v_subset_mem_l I rank (v_power_mem_l I rank limδ uV power)
    (fun x hx => (power x).mpr ((law x).mp hx).1)
  have ca : Ft_le_d c a := ⟨U,Xa,uc,ua,fun v hv => ku v (trK Xa xaK v hv),fun x hx => by
    obtain_dep ⟨t,ta,hit⟩ := ((law x).mp hx).2.1
    exact ⟨t,ta,fun v => ⟨fun hv => ⟨hit.1 v hv,(ua v).mpr (hit.2.1 v hv)⟩,fun ⟨vx,vu⟩ => by
      obtain_dep ⟨z,za,vz⟩ := (ua v).mp vu
      exact hit.2.2 z za v vz vx⟩⟩⟩
  exact_pack ⟨κ,K,c,E,U,κδ,rK,bK,⟨cV,U,T,uc,stat⟩,ca,uc,ku,ef,fun n D e nd ne => by
    obtain_dep ⟨f,_,nf⟩ := ff.2.2 n (ef.input_mem_of_pairMember ne)
    exact ⟨(read n D e f nd ne nf).1,fun x xc hn => ((law x).mp xc).2.2 n hn e ne⟩⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullCapture
