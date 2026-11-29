import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightRank
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveProgram

/-! # 末行序数边表在带秩数字副本中逐项保留 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

theorem il_height_code_read_l (K : M.Models KP) {ω D R B F o p : M.Domain} {v w : Fin 22 → M.Domain}
    (dw : M.MemberSubset D ω) (oD : M.mem o D) (iso : Wc_iso_d D R B F)
    (root : Rd_entry_d o p F) (edge : ∀ i, Rd_entry_d (v i) (w i) F) :
    il_height_query_m.denote (fun x => M.mem x ω) (fun x => M.mem x D)
      (fun x y => M.PairMember (kp_pair_l K) x y R) (Fin.lastCases o v) ↔
      Rt_tuple_d w p ∧ Il_height_cols_d K w := by
  have eg : ∀ i, Rd_entry_d (Fin.lastCases o v i) (Fin.lastCases p w i) F := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using root
    · simpa only [Fin.lastCases_castSucc] using edge j
  refine (il_height_query_l (kp_pair_l K) dw).trans
    ((wc_delta_denote_l K p ⟨o,oD⟩ iso _ _ eg il_height_root_m il_height_root_closed_l
      il_height_root_delta_l).trans ?_)
  simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using
    (il_height_root_sat_l K (⟨Fin.lastCases p w,fun _ => p⟩ : Env M 23))

variable (ZC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l ZC
local notation "K" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 固定传递锚包含自然数对。实际根记录进入可数壳后，整个末序数边集仍是原集合。 -/
theorem il_height_code_l {ω P A θ V E S k I₀ J₀ h : M.Domain} {v : Fin 22 → M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (rank : V_d I θ V)
    (aw : M.MemberSubset A V) (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ord : Wc_iso_d I₀ J₀ θ h) (prod : M.IsCartesianProduct I P ω ω)
    (pA : M.MemberSubset P A) (ωA : M.mem ω A) (atω : v 1 = ω)
    (vV : ∀ i, M.mem (v i) V) (hist : Il_height_cols_d K v)
    (fixed : List (Fin 22 × {l : M.Domain // M.mem l E}))
    (fixSlots : ∀ q ∈ fixed, Rd_entry_d q.2.val (v q.1) k) :
    ∃ (b p B D R F H : M.Domain) (e : Rt_env ω 23),
      Rc_read_d I ω b p ∧ Wc_iso_d D R B F ∧ Il_archive_data_d ω P I₀ J₀ E S D R H il_height_query_m fixed e ∧
      Cp0_d E D B H F k ∧ Rd_entry_d (e 20).val (v 20) F := by
  obtain ⟨p₀,tuple⟩ := rt_tuple_exists_l K v
  have pV := rt_tuple_rank_l Z lim rank vV tuple
  have packed : ∀ i, M.mem (Fin.lastCases p₀ v i) V := by
    intro i
    exact Fin.lastCases (by simpa only [Fin.lastCases_last] using pV)
      (fun j => by simpa only [Fin.lastCases_castSucc] using vV j) i
  obtain ⟨f,fromA,_⟩ := ZF.exists_inverseBijectionWithPairs Z I (ref.bijection_l K)
  have size : M.CardinalLessOrEqual I A ω := ⟨f,fromA.1.1.mono_target_l I ew,fromA.1.2⟩
  obtain ⟨B,j,u,trB,sizeB,sub,inside,fix,inj,mem,keep,entry,preserve⟩ :=
    sc_countable_params_l ZC hw (v_transitive_l I rank) ⟨p₀,pV⟩ ref.transitive size aw (Fin.lastCases p₀ v) packed
  let p := u (Fin.last 22)
  let w : Fin 22 → M.Domain := fun i => u i.castSucc
  have sat := (il_height_root_sat_l K (⟨Fin.lastCases p₀ v,fun _ => ω⟩ : Env M 23)).mpr (by
    simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using
      (show Rt_tuple_d v p₀ ∧ Il_height_cols_d K v from ⟨tuple,hist⟩))
  obtain ⟨record,check⟩ := (il_height_root_sat_l K (⟨u,fun _ => ω⟩ : Env M 23)).mp
    ((preserve il_height_root_m il_height_root_closed_l il_height_root_delta_l).mpr sat)
  have fixed (i : Fin 22) (hi : M.mem (v i) A) : w i = v i :=
    (fix i.castSucc (by simpa only [Fin.lastCases_castSucc] using hi)).trans (Fin.lastCases_castSucc i)
  have wo : w 1 = ω := (fixed 1 (atω.symm ▸ ωA)).trans atω
  have e20 : Rd_entry_d (w 20) (v 20) j := by
    simpa only [w,Fin.lastCases_castSucc] using entry (20 : Fin 22).castSucc
  have bound (r : M.Domain) (b : M.Domain) (rr : Rw_bound_d b r) (eq : b = ω) : M.MemberSubset r A := by
    intro q hq
    obtain ⟨a,ab,c,cb,tag⟩ := rr q hq
    exact pA q ((prod q).mpr ⟨a,eq ▸ ab,c,eq ▸ cb,tag⟩)
  have out : w 20 = v 20 := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun hx => (mem x (w 20) x (v 20) (keep x (bound _ _ (check.edge_bound_l K) wo x hx)) e20).mp hx,
      fun hx => (mem x (w 20) x (v 20) (keep x (bound _ _ (hist.edge_bound_l K) atω x hx)) e20).mpr hx⟩
  obtain ⟨b,o,D,R,F,binary,ow,zero,read,iso,op⟩ := rc_read_on_l Z hw trB (inside (Fin.last 22)) sizeB
  have oD := (iso.function.bound_l op).1
  obtain ⟨s,slots⟩ := Classical.axiomOfChoice (fun i : Fin 22 => iso.onto (w i) (inside i.castSucc))
  have dw : M.MemberSubset D ω := by
    obtain ⟨_,rel,_,diag,_,_⟩ := read
    exact fun i hi => (rel.2 i i ((diag i).mp hi)).1
  have rp : M.MemberSubset R P := by
    obtain ⟨_,_,_,_,pairs,digits⟩ := read
    intro q hq
    obtain ⟨a,b,tag⟩ := pairs q hq
    obtain ⟨ad,bd,_,_⟩ := (digits a b).mp ⟨q,tag,hq⟩
    exact (prod q).mpr ⟨a,dw a ad,b,dw b bd,tag⟩
  obtain ⟨g,fn,gr⟩ := ZF.exists_compositionFunction Z I (fn0_function_l K iso.function) inj.1
  have rel x y a b (xy : Rd_entry_d x y R) (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) : M.mem a b := by
    obtain ⟨_,d,xd,da⟩ := (gr x a).mp xa
    obtain ⟨_,e,ye,eb⟩ := (gr y b).mp yb
    exact (mem d e a b da eb).mp ((iso.member x (iso.function.bound_l xd).1 y (iso.function.bound_l ye).1
      d (iso.function.bound_l xd).2 e (iso.function.bound_l ye).2 xd ye).mp xy)
  obtain ⟨g,rg⟩ := il_real_rank_exists_l Z rank fn rel
  obtain ⟨U,num,_⟩ := rg.number_l K ord
  obtain ⟨H,match',cp⟩ := il_anchor_exists_l K ref iso sub
  let o' : {x : M.Domain // M.mem x ω} := ⟨o,dw o oD⟩
  let e : Rt_env ω 23 := Fin.lastCases o' (Fin.lastCases o' (fun i => ⟨s i,dw _ (slots i).1⟩))
  have eval : (fun i : Fin 23 => (e i.castSucc).val) = Fin.lastCases o s := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last,o']
    · simp only [e,Fin.lastCases_castSucc]
  have eroot : (e (Fin.last 22).castSucc).val = o := by simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last,o']
  have eslot i : (e (Fin.castSucc (Fin.castSucc i))).val = s i := by simp only [e,Fin.lastCases_castSucc]
  have typed (i : Fin 23) : M.mem (e i.castSucc).val D := by
    refine Fin.lastCases (motive := fun j => M.mem (e j.castSucc).val D) ?_ (fun j => ?_) i
    · exact eroot.symm ▸ oD
    · exact (eslot j).symm ▸ (slots j).1
  have test : nr_eval_d ω D R il_height_query_m e := by
    unfold nr_eval_d
    rw [eval]
    exact (il_height_code_read_l K dw oD iso op (fun i => (slots i).2)).mpr ⟨record,check⟩
  refine ⟨b,p,B,D,R,F,H,e,⟨binary,o,D,R,B,F,ow,zero,read,iso,op⟩,iso,
    ⟨dw,rp,typed,test,iso.extensional_l Z.1,⟨U,num⟩,match',?_⟩,cp,?_⟩
  · intro q hq
    have ja := fixSlots q hq
    obtain ⟨x,xD,jx⟩ := match'.1.2.1 q.2.val q.2.property
    have xa := (cp.value_l match'.1 iso.function jx).mp ja
    have va : Rd_entry_d (s q.1) (v q.1) F := fixed q.1 (ref.function.bound_l ja).2 ▸ (slots q.1).2
    have eq := iso.injective x xD (s q.1) (slots q.1).1 (v q.1) (iso.function.bound_l va).2 xa va
    exact (eslot q.1).symm ▸ eq ▸ jx
  · exact out ▸ (slots 20).2

end YesMetaZFC.SetTheory.Pmax
