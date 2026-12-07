import YesMetaZFC.SetTheory.Pmax.Condition.HistoryHereditary
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.SetTheory.HereditarySequences

section _merged_0_ArchiveHereditary
/-! # 原迭代有界证书的遗传大小 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 不论箭头是否到达末行，两边的全部有限赋值和真值表都在同一个 Hχ。 -/
theorem co_sft_hchi_l {ω χ K L C X R Y S j A B T U : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (cK : M.mem C K) (xK : M.mem X K) (yK : M.mem Y K)
    (check : Sft_arrow_d kp ω L C X R Y S j A B T U) :
    M.mem A K ∧ M.mem B K ∧ M.mem T K ∧ M.mem U K := by
  have space {D J} (dK : M.mem D K) (f : Sft_fseq_d ω D J) : M.mem J K := by
    obtain_dep ⟨V,vK,hV⟩ := ZFC.h_fseq_l CM hw reg wχ layer dK
    have read := (sft_fseq_iff_l Z hw).mp f
    exact (Z.1.eq_of_same_members V J fun x => (hV x).trans (read x).symm) ▸ vK
  obtain_dep ⟨a,b,_,t,u,_,_⟩ := check
  have aK := space xK a
  have bK := space yK b
  exact ⟨aK,bK,ZFC.h_relation_l CM hw reg wχ layer cK aK t,ZFC.h_relation_l CM hw reg wχ layer cK bK u⟩

/-- 容许子集族是原对象族的实际迹像，所用大小界来自原族本身。 -/
private theorem co_traces_hchi_l {ω χ K X D t R A : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (xK : M.mem X K) (dK : M.mem D K) (h : Rt_traces0_d X X D t R A) : M.mem A K := by
  let ρ : Env M 4 := ⟨fun i => [X,D,t,R].get i,fun _ => X⟩
  let φ : BinarySchema 4 := {code := closedₛ rt_trace0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat B C : φ.denote ρ B C ↔ Rt_trace0_d X D t R B C := readₛ rt_trace0_sat_l Z.1 ..
  have unique B C E (c : Rt_trace0_d X D t R B C) (e : Rt_trace0_d X D t R B E) : C = E := by
    exact Z.1.eq_of_same_members C E (fun x => ⟨fun xc => (e.2 x (c.1 x xc)).mpr ((c.2 x (c.1 x xc)).mp xc),
      fun xe => (c.2 x (e.1 x xe)).mpr ((e.2 x (e.1 x xe)).mp xe)⟩)
  obtain_dep ⟨f,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := A)
    (fun B BX => (h.2 B BX).imp fun C h => (sat B C).mpr h.2)
    (fun B _ C E c e => unique B C E ((sat B C).mp c) ((sat B E).mp e))
    (fun B C BX p => by
      obtain_dep ⟨C',C'A,hC'⟩ := h.2 B BX
      exact unique B C' C hC' ((sat B C).mp p) ▸ C'A)
  obtain_dep ⟨μ,μχ,count⟩ := ZF.hmem_size_l I Z ((layer X).mp xK)
  have onto C (CA : M.mem C A) : ∃ B, M.mem B X ∧ Rd_entry_d B C f := by
    obtain_dep ⟨B,BX,trace⟩ := h.1 C CA
    exact ⟨B,BX,(read B C).mpr ⟨BX,(sat B C).mpr trace⟩⟩
  exact ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun C CA => ZF.h_subsets_l I Z reg.isLimitOrdinal layer dK C ((h.1 C CA).elim fun _ v => v.2.1))
    μχ (ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem μχ) count fn onto)

/-- 规范后继记录只用源的坐标迹和实际代表族，二十列的遗传大小由原行控制。 -/
theorem co_succ_record_hchi_l {ω χ K L C X R κ J H a₀ B₀ T₀ j₀ p S : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (cK : M.mem C K) (xK : M.mem X K) (bK : M.mem B₀ K) (count : M.CardinalLessOrEqual I X ω)
    (h : Il_succ_record0_d kp S p ω L C X R κ J H a₀ B₀ T₀ j₀) : M.mem p K := by
  obtain_dep ⟨v,_,tuple,sub,_,_,gen,data,_,chart,rename,_,_⟩ := h
  let kl := reg.isLimitOrdinal
  let closed := ZF.h_transitive_l I Z layer
  have graph {D V f} (dK : M.mem D K) (vK : M.mem V K) (fn : Fn0_d D V f) : M.mem f K :=
    ZFC.h_function_l CM hw reg wχ layer dK ((fn0_function_l kp fn).mono_target_l I (closed V vK))
  have dK := ZF.h_subsets_l I Z kl layer xK (v 1) sub
  obtain_dep ⟨ft,hft₁,hft₂,sets,ul,hul,family,raw,fj,hfj⟩ := data
  have m := (rp_model0_iff_l kp).mp raw
  have aK := co_traces_hchi_l CM hw reg wχ layer xK dK sets
  have uK := ZF.h_subsets_l I Z kl layer aK (v 4) (rul0_iff_l.mp ul).admissible
  have fK := ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun f hf => graph dK xK (family.1 f hf).1) wχ (rc_family0_countable_l Z hw count ft family)
  have yK := ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun b hb => ZF.h_subsets_l I Z kl layer fK b (fun f hf => m.map.member_family_l I hb hf))
    wχ (Il_rel_data0_d.countable_l Z hw count ⟨ft,hft₁,hft₂,sets,ul,hul,family,raw,fj,hfj⟩)
  have rK := ZFC.h_relation_l CM hw reg wχ layer yK yK (R := v 9) (fun p hp => by
    obtain_dep ⟨x,y,xy⟩ := m.code.2.2.1 p hp
    obtain_dep ⟨hx,hy⟩ := m.code.2.2.2 x y ⟨p,xy,hp⟩
    exact ⟨x,hx,y,hy,xy⟩)
  have codeK := ZFC.h_kpair_l CM hw reg wχ layer m.code.1 yK rK
  obtain_dep ⟨jK,kK,tK,u₀K⟩ := co_sft_hchi_l CM hw reg wχ layer cK xK yK chart
  obtain_dep ⟨j'K,k'K,t'K,u'K⟩ := co_sft_hchi_l CM hw reg wχ layer cK yK bK rename
  apply co_hchi_tuple_l CM hw reg wχ layer tuple
  refine Fin.cases (closed X xK _ gen.1) ?_
  refine Fin.cases dK (Fin.cases (graph dK xK ft) ?_)
  refine Fin.cases aK (Fin.cases uK (Fin.cases codeK ?_))
  refine Fin.cases fK (Fin.cases (graph fK yK (fn0_of_function_l kp m.map.projection)) (Fin.cases yK (Fin.cases rK ?_)))
  refine Fin.cases (graph xK yK fj) (Fin.cases (graph yK bK rename.2.2.1) ?_)
  refine Fin.cases jK (Fin.cases kK (Fin.cases tK (Fin.cases u₀K ?_)))
  refine Fin.cases j'K (Fin.cases k'K (Fin.cases t'K (Fin.cases u'K ?_)))
  exact fun i : Fin 0 => Fin.elim0 i

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ArchiveHereditary

section _merged_1_ArchiveCollect
/-! # 同一 Hχ 内收集原迭代全部有界证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 原箭头的记录所见模型、图和内部真值表都位于受保护片段。 -/
private theorem co_history_arrow_hchi_l {ω χ K S L C α Q G r p : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (cK : M.mem C K) (aK : M.mem α K) (qK : M.mem Q K) (gK : M.mem G K)
    (h : Il_history_arrow0_d kp S ω L C α Q G r p) : M.mem p K := by
  obtain_dep ⟨i,_,j,_,c,_,X,_,R,_,d,_,Y,_,V,_,f,_,J,_,F,_,T,_,U,_,tuple,iα,jα,_,ic,jd,src,dst,rf,test⟩ := h
  let tr := ZF.h_transitive_l I Z layer
  have c₀ := (rd_entry_transitive_l tr qK ic).2
  have d₀ := (rd_entry_transitive_l tr qK jd).2
  obtain_dep ⟨xK,rK⟩ := src.1.mem_l M tr c₀
  obtain_dep ⟨yK,vK⟩ := dst.1.mem_l M tr d₀
  obtain_dep ⟨jK,fK,tK,uK⟩ := co_sft_hchi_l CM hw reg wχ layer cK xK yK test
  apply co_hchi_tuple_l CM hw reg wχ layer tuple
  refine Fin.cases (tr α aK i iα) (Fin.cases (tr α aK j jα) (Fin.cases c₀ (Fin.cases xK (Fin.cases rK ?_))))
  refine Fin.cases d₀ (Fin.cases yK (Fin.cases vK (Fin.cases ((rd_entry_transitive_l tr gK rf).2) ?_)))
  refine Fin.cases jK (Fin.cases fK (Fin.cases tK (Fin.cases uK ?_)))
  exact fun k : Fin 0 => Fin.elim0 k

/-- 每张档案按自己的实际定义域收集。共同传递支撑及两份检查表都属于原 Hχ。 -/
theorem co_history_hchi_certificate_l {ω χ K L C P α T Q G H z c X R κ J : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (aK : M.mem α K) (tK : M.mem T K) (qK : M.mem Q K) (gK : M.mem G K) (hK : M.mem H K) (cK : M.mem C K)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I ω X R) (uniform : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (count : ∀ i k a A R, M.mem i α → M.SuccessorOf i k → Rd_entry_d k a Q → Smdl_d I a A R →
      M.CardinalLessOrEqual I A ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∃ S D W A U B, M.mem S K ∧ M.mem D K ∧ M.mem W K ∧ M.mem A K ∧ M.mem U K ∧ M.mem B K ∧
      Il_history0_d kp S ω L C α T Q G z κ J H D W A U B := by
  let tr := ZF.h_transitive_l I Z layer
  let kl := reg.isLimitOrdinal
  obtain_dep ⟨U,B,rB,fnB,arrows⟩ := il_history_arrows_collect_l CM hw diag (L := L) codes
  obtain_dep ⟨D,W,A,S₀,dom,fnA,rA,tr₀,inc,records⟩ := il_history_records_collect_l CM hw diag linear hz empty root src
    κX JX kX theory uniform steps count prod ops codes
  obtain_dep ⟨V,tc⟩ := ZF.tc_exists_l I Z U
  have test := arrows V tc.1 (tc.1 U tc.2.1)
  have codeU p (pU : M.mem p U) : M.mem p K := by
    obtain_dep ⟨r,rp⟩ := (rB p).mp pU
    exact co_history_arrow_hchi_l CM hw reg wχ layer cK aK qK gK (test.2.2 r (fnB.input_mem_of_pairMember rp) p pU rp)
  have codeW p (pW : M.mem p W) : M.mem p K := by
    obtain_dep ⟨i,ip⟩ := (rA p).mp pW
    obtain_dep ⟨k,g,j,d,J',a,X',R',b,Y,T',f,sk,_,_,_,_,ka,ma,ib,_,rec⟩ := records i p ip
    have xK := (ma.1.mem_l M tr ((rd_entry_transitive_l tr qK ka).2)).1
    have yK := (rec.target_l.1.mem_l M tr ((rd_entry_transitive_l tr qK ib).2)).1
    exact co_succ_record_hchi_l CM hw reg wχ layer cK xK yK
      (count i k a X' R' ((dom i).mp (fnA.input_mem_of_pairMember ip)).1 sk ka ((smdl0_iff_l kp).mp ma)) rec
  have image {D A F} (dK : M.mem D K) (fn : M.IsSetFunctionFromTo I F D A) (range : M.IsRangeOf I A F)
      (inside : M.MemberSubset A K) : M.mem A K ∧ M.mem F K := by
    obtain_dep ⟨μ,μχ,small⟩ := ZF.hmem_size_l I Z ((layer D).mp dK)
    have bound := ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem μχ) small fn (fun x xA =>
      ((range x).mp xA).imp fun y yx => ⟨fn.input_mem_of_pairMember yx,yx⟩)
    exact ⟨ZFC.h_small_closed_l I CM hw reg wχ layer inside μχ bound,
      ZFC.h_function_l CM hw reg wχ layer dK (fn.mono_target_l I inside)⟩
  have dK := ZF.h_subsets_l I Z kl layer aK D (fun i hi => ((dom i).mp hi).1)
  obtain_dep ⟨wK,AK⟩ := image dK fnA rA codeW
  obtain_dep ⟨uK,BK⟩ := image tK fnB rB codeU
  let v : Fin 5 → M.Domain := fun i => [Q,G,H,W,U].get i
  obtain_dep ⟨p,code⟩ := rt_tuple_exists_l kp v
  have pK := co_hchi_tuple_l CM hw reg wχ layer code
    (Fin.cases qK (Fin.cases gK (Fin.cases hK (Fin.cases wK (Fin.cases uK fun i => Fin.elim0 i)))))
  obtain_dep ⟨S,μ,tc,μχ,small⟩ := (layer p).mp pK
  have sK := (layer S).mpr (ZF.hmem_of_subset_l I Z kl tc.1 (fun _ h => h) μχ small)
  have slots := Rt_tuple_d.members_l (k := 4) (v := v) code tc.1 tc.2.1
  have qS : M.mem Q S := slots 0
  have gS : M.mem G S := slots 1
  have hS : M.mem H S := slots 2
  have wS : M.MemberSubset W S := tc.1 W (slots 3)
  have uS : M.MemberSubset U S := tc.1 U (slots 4)
  have succ : Il_history_successors0_d kp S ω L C α Q G z κ J H D W A :=
    ⟨fun i hi => ((dom i).mp hi).1,
      fun i hi => ⟨fun h => ((dom i).mp h).2.imp fun _ s => ⟨s.predecessor_mem,s⟩,
        fun ⟨k,_,s⟩ => (dom i).mpr ⟨hi,k,s⟩⟩,
      fn0_of_function_l kp fnA,wS,fun i _ p hp ip => Il_history_record_d.bounded_l kp tc.1 qS gS hS (wS p hp) (records i p ip)⟩
  refine_pack ⟨S,D,W,A,U,B,sK,dK,wK,AK,uK,BK,tc.1,qS,gS,hS,?_,fun x _ y _ v _ xy xv => steps.1.2 x y v xy xv,
    ⟨il_history_core0_archive_l Z tc.1 qS gS diag linear,arrows S tc.1 uS⟩,succ,(il_input_limits0_iff_l Z).mpr limits⟩
  intro p pH
  obtain_dep ⟨x,y,xy⟩ := steps.1.1 p pH
  have h := rd_entry_transitive_l tc.1 hS ⟨p,xy,pH⟩
  exact ⟨x,h.1,y,h.2,xy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ArchiveCollect
