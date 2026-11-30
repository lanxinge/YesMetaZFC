import YesMetaZFC.SetTheory.Pmax.Condition.HistoryHereditary
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.SetTheory.HereditarySequences

/-! # 原迭代有界证书的遗传大小 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 不论箭头是否到达末行，两边的全部有限赋值和真值表都在同一个 Hχ。 -/
theorem co_sft_hchi_l {ω χ K L C X R Y S j A B T U : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (cK : M.mem C K) (xK : M.mem X K) (yK : M.mem Y K)
    (check : Sft_arrow_d kp ω L C X R Y S j A B T U) :
    M.mem A K ∧ M.mem B K ∧ M.mem T K ∧ M.mem U K := by
  have space {D J} (dK : M.mem D K) (f : Sft_fseq_d ω D J) : M.mem J K := by
    obtain ⟨V,vK,hV⟩ := ZFC.h_fseq_l CM hw reg wχ layer dK
    have read := (sft_fseq_iff_l Z hw).mp f
    exact (Z.1.eq_of_same_members V J fun x => (hV x).trans (read x).symm) ▸ vK
  obtain ⟨a,b,_,t,u,_,_⟩ := check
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
  obtain ⟨f,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := A)
    (fun B BX => (h.2 B BX).imp fun C h => (sat B C).mpr h.2)
    (fun B _ C E c e => unique B C E ((sat B C).mp c) ((sat B E).mp e))
    (fun B C BX p => by
      obtain ⟨C',C'A,hC'⟩ := h.2 B BX
      exact unique B C' C hC' ((sat B C).mp p) ▸ C'A)
  obtain ⟨μ,μχ,count⟩ := ZF.hmem_size_l I Z ((layer X).mp xK)
  have onto C (CA : M.mem C A) : ∃ B, M.mem B X ∧ Rd_entry_d B C f := by
    obtain ⟨B,BX,trace⟩ := h.1 C CA
    exact ⟨B,BX,(read B C).mpr ⟨BX,(sat B C).mpr trace⟩⟩
  exact ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun C CA => ZF.h_subsets_l I Z reg.isLimitOrdinal layer dK C ((h.1 C CA).elim fun _ v => v.2.1))
    μχ (ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem μχ) count fn onto)

/-- 规范后继记录只用源的坐标迹和实际代表族，二十列的遗传大小由原行控制。 -/
theorem co_succ_record_hchi_l {ω χ K L C X R κ J H a₀ B₀ T₀ j₀ p S : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (cK : M.mem C K) (xK : M.mem X K) (bK : M.mem B₀ K) (count : M.CardinalLessOrEqual I X ω)
    (h : Il_succ_record0_d kp S p ω L C X R κ J H a₀ B₀ T₀ j₀) : M.mem p K := by
  obtain ⟨v,_,tuple,sub,_,_,gen,data,_,chart,rename,_,_⟩ := h
  let kl := reg.isLimitOrdinal
  let closed := ZF.h_transitive_l I Z layer
  have graph {D V f} (dK : M.mem D K) (vK : M.mem V K) (fn : Fn0_d D V f) : M.mem f K :=
    ZFC.h_function_l CM hw reg wχ layer dK ((fn0_function_l kp fn).mono_target_l I (closed V vK))
  have dK := ZF.h_subsets_l I Z kl layer xK (v 1) sub
  obtain ⟨ft,_,_,sets,ul,_,family,raw,fj,_⟩ := data
  have m := (rp_model0_iff_l kp).mp raw
  have aK := co_traces_hchi_l CM hw reg wχ layer xK dK sets
  have uK := ZF.h_subsets_l I Z kl layer aK (v 4) (rul0_iff_l.mp ul).admissible
  have fK := ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun f hf => graph dK xK (family.1 f hf).1) wχ (rc_family0_countable_l Z hw count ft family)
  have yK := ZFC.h_small_closed_l I CM hw reg wχ layer
    (fun b hb => ZF.h_subsets_l I Z kl layer fK b (fun f hf => m.map.member_family_l I hb hf))
    wχ (Il_rel_data0_d.countable_l Z hw count ⟨ft,‹_›,‹_›,sets,ul,‹_›,family,raw,fj,‹_›⟩)
  have rK := ZFC.h_relation_l CM hw reg wχ layer yK yK (R := v 9) (fun p hp => by
    obtain ⟨x,y,xy⟩ := m.code.2.2.1 p hp
    obtain ⟨hx,hy⟩ := m.code.2.2.2 x y ⟨p,xy,hp⟩
    exact ⟨x,hx,y,hy,xy⟩)
  have codeK := ZFC.h_kpair_l CM hw reg wχ layer m.code.1 yK rK
  obtain ⟨jK,kK,tK,u₀K⟩ := co_sft_hchi_l CM hw reg wχ layer cK xK yK chart
  obtain ⟨j'K,k'K,t'K,u'K⟩ := co_sft_hchi_l CM hw reg wχ layer cK yK bK rename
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
