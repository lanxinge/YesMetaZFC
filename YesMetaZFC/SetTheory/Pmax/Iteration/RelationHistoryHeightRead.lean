import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightRank
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveProgram
import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead
import YesMetaZFC.Model.SetTheory.Relations.NumericRowSlot
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramImage
import YesMetaZFC.SetTheory.Descriptive.Analytic.OrdinalBound

section _merged_0_RelationHistoryHeightCode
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
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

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
  obtain_dep ⟨f,fromA,_⟩ := ZF.exists_inverseBijectionWithPairs Z I (ref.bijection_l K)
  have size : M.CardinalLessOrEqual I A ω := ⟨f,fromA.1.1.mono_target_l I ew,fromA.1.2⟩
  obtain_dep ⟨B,j,u,trB,sizeB,sub,inside,fix,inj,mem,keep,entry,preserve⟩ :=
    sc_countable_params_l ZC hw (v_transitive_l I rank) ⟨p₀,pV⟩ ref.transitive size aw (Fin.lastCases p₀ v) packed
  let p := u (Fin.last 22)
  let w : Fin 22 → M.Domain := fun i => u i.castSucc
  have sat := (il_height_root_sat_l K (⟨Fin.lastCases p₀ v,fun _ => ω⟩ : Env M 23)).mpr (by
    simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using
      (show Rt_tuple_d v p₀ ∧ Il_height_cols_d K v from ⟨tuple,hist⟩))
  obtain_dep ⟨record,check⟩ := (il_height_root_sat_l K (⟨u,fun _ => ω⟩ : Env M 23)).mp
    ((preserve il_height_root_m il_height_root_closed_l il_height_root_delta_l).mpr sat)
  have fixed (i : Fin 22) (hi : M.mem (v i) A) : w i = v i :=
    (fix i.castSucc (by simpa only [Fin.lastCases_castSucc] using hi)).trans (Fin.lastCases_castSucc i)
  have wo : w 1 = ω := (fixed 1 (atω.symm ▸ ωA)).trans atω
  have e20 : Rd_entry_d (w 20) (v 20) j := by
    simpa only [w,Fin.lastCases_castSucc] using entry (20 : Fin 22).castSucc
  have bound (r : M.Domain) (b : M.Domain) (rr : Rw_bound_d b r) (eq : b = ω) : M.MemberSubset r A := by
    intro q hq
    obtain_dep ⟨a,ab,c,cb,tag⟩ := rr q hq
    exact pA q ((prod q).mpr ⟨a,eq ▸ ab,c,eq ▸ cb,tag⟩)
  have out : w 20 = v 20 := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun hx => (mem x (w 20) x (v 20) (keep x (bound _ _ (check.edge_bound_l K) wo x hx)) e20).mp hx,
      fun hx => (mem x (w 20) x (v 20) (keep x (bound _ _ (hist.edge_bound_l K) atω x hx)) e20).mpr hx⟩
  obtain_dep ⟨b,o,D,R,F,binary,ow,zero,read,iso,op⟩ := rc_read_on_l Z hw trB (inside (Fin.last 22)) sizeB
  have oD := (iso.function.bound_l op).1
  obtain_dep ⟨s,slots⟩ := Classical.axiomOfChoice (fun i : Fin 22 => iso.onto (w i) (inside i.castSucc))
  have dw : M.MemberSubset D ω := by
    obtain_dep ⟨_,rel,_,diag,_,_⟩ := read
    exact fun i hi => (rel.2 i i ((diag i).mp hi)).1
  have rp : M.MemberSubset R P := by
    obtain_dep ⟨_,_,_,_,pairs,digits⟩ := read
    intro q hq
    obtain_dep ⟨a,b,tag⟩ := pairs q hq
    obtain_dep ⟨ad,bd,_,_⟩ := (digits a b).mp ⟨q,tag,hq⟩
    exact (prod q).mpr ⟨a,dw a ad,b,dw b bd,tag⟩
  obtain_dep ⟨g,fn,gr⟩ := ZF.exists_compositionFunction Z I (fn0_function_l K iso.function) inj.1
  have rel x y a b (xy : Rd_entry_d x y R) (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) : M.mem a b := by
    obtain_dep ⟨_,d,xd,da⟩ := (gr x a).mp xa
    obtain_dep ⟨_,e,ye,eb⟩ := (gr y b).mp yb
    exact (mem d e a b da eb).mp ((iso.member x (iso.function.bound_l xd).1 y (iso.function.bound_l ye).1
      d (iso.function.bound_l xd).2 e (iso.function.bound_l ye).2 xd ye).mp xy)
  obtain_dep ⟨g,rg⟩ := il_real_rank_exists_l Z rank fn rel
  obtain_dep ⟨U,num,_⟩ := rg.number_l K ord
  obtain_dep ⟨H,match',cp⟩ := il_anchor_exists_l K ref iso sub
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
  refine_pack ⟨b,p,B,D,R,F,H,e,⟨binary,o,D,R,B,F,ow,zero,read,iso,op⟩,iso,
    ⟨dw,rp,typed,test,iso.extensional_l Z.1,⟨U,num⟩,match',?_⟩,cp,?_⟩
  · intro q hq
    have ja := fixSlots q hq
    obtain_dep ⟨x,xD,jx⟩ := match'.1.2.1 q.2.val q.2.property
    have xa := (cp.value_l match'.1 iso.function jx).mp ja
    have va : Rd_entry_d (s q.1) (v q.1) F := fixed q.1 (ref.function.bound_l ja).2 ▸ (slots q.1).2
    have eq := iso.injective x xD (s q.1) (slots q.1).1 (v q.1) (iso.function.bound_l va).2 xa va
    exact (eslot q.1).symm ▸ eq ▸ jx
  · exact out ▸ (slots 20).2

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryHeightCode

section _merged_1_RelationHistoryHeightRead
/-! # 末行序数边的固定地址和有限读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}}

/-- 固定传递编号直接给出自然数对到序数边列的整张地址图。 -/
theorem il_height_address_l (kp : M.Models KP) {ω P A E S k t : M.Domain}
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (keys : ∀ p r, M.mem p P → KPair_d M r t p → M.mem r A) :
    ∃ J, M.IsSetFunctionFromTo (kp_pair_l kp) J P ω ∧
      ∀ a b i, Ab_address0_d P J a b i ↔ ∃ p, M.mem p P ∧ KPair_d M p a b ∧ Nr_tag_coord_d A k t p i := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ[nr_tag_coord_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] nr_tag_coord_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ nr_tag_coord_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [A,k,t].get i,fun _ => A⟩
  have sat p i : φ.toBinarySchema.denote ρ p i ↔ Nr_tag_coord_d A k t p i :=
    readₛ nr_tag_coord_sat_l (hE := kp.1) ..
  obtain_dep ⟨J,fn,read⟩ := co_bounded_graph_l kp φ ρ (A := P) (B := ω) (by
    intro p pP
    obtain_dep ⟨r,tag⟩ := (kp_pair_l kp).total t p
    have rA := keys p r pP tag
    obtain_dep ⟨i,iE,ir⟩ := ref.onto r rA
    exact ⟨i,ew i iE,(sat p i).mpr ⟨r,rA,tag,ir⟩⟩) (by
    intro p _ i j ip jp
    obtain_dep ⟨a,aA,tag,ia⟩ := (sat p i).mp ip
    obtain_dep ⟨b,bA,tag',jb⟩ := (sat p j).mp jp
    have eq := kpair_unique_l M kp.1 tag tag'
    exact ref.injective i (ref.function.bound_l ia).1 j (ref.function.bound_l jb).1 a aA ia (eq.symm ▸ jb))
  exact ⟨J,fn0_function_l kp fn,fun a b i => exists_congr fun p =>
    ⟨fun ⟨pP,tag,pi⟩ => ⟨pP,tag,(sat p i).mp ((read p i).mp pi).2⟩,
      fun ⟨pP,tag,h⟩ => ⟨pP,tag,(read p i).mpr ⟨pP,(sat p i).mpr h⟩⟩⟩⟩

private noncomputable def il_height_edge_tpl_m : Nr_tpl 9 10 4 where
  guard := .conj (.mem (.bound 1) (.bound 10)) <| .conj (rd_entry0_m (.bound 0) (.bound 1) (.bound 12)) <|
    .conj (nr_slot_m (20 : Fin 24) (.bound 9) (.bound 1) (.bound 2)) <| .conj (.mem (.bound 3) (.bound 11)) <|
    .conj (rd_entry0_m (.bound 4) (.bound 3) (.bound 12)) <|
    .conj (kpair0_m (.bound 6) (.bound 5) (.bound 2)) <|
    .neg (.iff (Formula.extensionalEq (.bound 7) (.bound 18)) (Formula.extensionalEq (.bound 8) (.bound 18)))
  closed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,nr_slot_closed_l _ _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  bounded := .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <| .conj (nr_slot_delta_l ..) <| .conj (.mem ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .neg (.iff (.atom ..) (.atom ..))
  tag := fun i => ([13,15,16,17] : List (Fin 19)).get i
  key := fun i => ([14,4,6,3] : List (Fin 19)).get i
  value := fun i => ([0,5,7,8] : List (Fin 9)).get i

noncomputable def il_height_edge_rule_m (ω A p q k ts z tm te th one : M.Domain) : Af_rule M :=
  il_height_edge_tpl_m.rule_m A k (fun i => [ω,p,q,k,ts,z,tm,te,th,one].get i)

theorem il_height_edge_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ω A p q k ts z tm te th one : M.Domain) :
    Af_rule.image_m e (il_height_edge_rule_m ω A p q k ts z tm te th one) =
      il_height_edge_rule_m (e ω) (e A) (e p) (e q) (e k) (e ts) (e z) (e tm) (e te) (e th) (e one) := by
  simp only [il_height_edge_rule_m,Nr_tpl.rule_image_l,Function.comp_def,nr_list_arg_image_l]
  rfl

/-- 一条四次查读规则把固定地址上的位锁定为实际末行序数边。 -/
theorem il_height_edge_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k D R B F H O ts z tm te th one f j p : M.Domain} {X Y : Nat → M.Domain} {e : Rt_env ω 23}
    (g : Nr_grid_d ω X Y) (ref : Wc_iso_d E S A k) (ew : M.MemberSubset E ω) (ωA : M.MemberSubset ω A)
    (rows : M.MemberSubset (X 23) A) (sq : M.MemberSubset (X 1) A)
    (ke : ∀ t q r, (t = te ∨ t = th) → M.mem q (X 1) → KPair_d M r t q → M.mem r A)
    (ff : Fn0_d ω ω f) (select : Nr_tag_value_d A k f ts z j) (jp : Rd_entry_d j p k)
    (pP : M.mem p (X 23)) (ep : Rt_tuple_d (fun l => (e l).val) p)
    (iso : Wc_iso_d D R B F) (slot : Rd_entry_d (e 20).val O F)
    (anchor : Il_anchor0_d E S D R H) (cp : Cp0_d E D B H F k)
    (readH : ∀ i, M.mem i E → ∀ x, Rd_entry_d i x H ↔ Nr_tag_value_d A k f tm i x)
    (readR : Nr_bits_read_d A k f one (X 1) te R) :
    ¬ (il_height_edge_rule_m ω A (X 23) (X 1) k ts z tm te th one).reject_d f ↔
      Nr_bits_read_d A k f one (X 1) th O := by
  let args (i : Fin 10) : M.Domain := [ω,X 23,X 1,k,ts,z,tm,te,th,one].get i
  have guard (v : Fin 9 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 9 10 (fun _ => M.Domain) v args,fun _ => A⟩ : Env M 19)
        il_height_edge_tpl_m.guard ↔
      M.mem (v 1) (X 23) ∧ Rd_entry_d (v 0) (v 1) k ∧
      (∃ η : Rt_env ω 23, Rt_tuple_d (fun l => (η l).val) (v 1) ∧ (η 20).val = v 2) ∧
      M.mem (v 3) (X 1) ∧ Rd_entry_d (v 4) (v 3) k ∧ KPair_d M (v 6) (v 5) (v 2) ∧
      ¬ (v 7 = one ↔ v 8 = one) := by
    simp only [il_height_edge_tpl_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l ext,
      nr_slot_sat_l ext,kpair0_sat_l ext,Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    rfl
  have rule := il_height_edge_tpl_m.rule_l (k := k) ext ωA ff args
  have owned {i q x} (iq : Rd_entry_d i q k) (ix : Rd_entry_d i x H) : Rd_entry_d x q F :=
    (cp.value_l anchor.1 iso.function ix).mp iq
  constructor
  · intro pass q qQ
    obtain_dep ⟨i,iE,iq⟩ := ref.onto q (sq q qQ)
    obtain_dep ⟨x,xD,ix⟩ := anchor.1.2.1 i iE
    have rx := (readH i iE x).mp ix
    have xω : M.mem x ω := by
      obtain_dep ⟨_,_,vx⟩ := rx
      exact (ff.bound_l vx).2
    obtain_dep ⟨r,tag⟩ := pair x (e 20).val
    have rQ := (g.square_l r).mpr ⟨x,xω,(e 20).val,(e 20).property,tag⟩
    obtain_dep ⟨u,ur⟩ := nr_tag_value_exists_l pair ew ref ff (fun r' h => ke te r r' (.inl rfl) rQ h)
    obtain_dep ⟨v,vr⟩ := nr_tag_value_exists_l pair ew ref ff (fun r' h => ke th q r' (.inr rfl) qQ h)
    have uO : u = one ↔ M.mem q O :=
      (nr_edge_eq_l ext ref ff g readR xω (e 20).property tag ur).trans
        (iso.member x xD (e 20).val (iso.function.bound_l slot).1 q (iso.function.bound_l (owned iq ix)).2
          O (iso.function.bound_l slot).2 (owned iq ix) slot)
    have uv : u = one ↔ v = one := Classical.byContradiction fun bad => by
      apply (not_congr rule).mp pass
      obtain_dep ⟨_,_,sel⟩ := id select
      obtain_dep ⟨_,_,ru⟩ := id ur
      obtain_dep ⟨_,_,rv⟩ := id vr
      let vals : List {a : M.Domain // M.mem a A} := [⟨j,ωA j (ff.bound_l sel).2⟩,⟨p,rows p pP⟩,
        ⟨(e 20).val,ωA _ (e 20).property⟩,⟨q,sq q qQ⟩,⟨i,ωA i (ew i iE)⟩,⟨x,ωA x xω⟩,
        ⟨r,sq r rQ⟩,⟨u,ωA u (ff.bound_l ru).2⟩,⟨v,ωA v (ff.bound_l rv).2⟩]
      let a : Fin 9 → M.Domain := fun l => (vals.get l).val
      refine ⟨a,fun l => (vals.get l).property,(guard a).mpr ⟨pP,jp,⟨e,ep,rfl⟩,qQ,iq,tag,bad⟩,?_⟩
      exact Fin.cases select (Fin.cases rx (Fin.cases ur (Fin.cases vr (fun l => Fin.elim0 l))))
    refine ⟨fun h => uO.mp (uv.mpr (nr_tag_value_unique_l ext ref ff vr h)),fun h => ?_⟩
    exact (uv.mp (uO.mpr h)) ▸ vr
  · intro bits
    apply (not_congr rule).mpr
    rintro ⟨a,_,h,reads⟩
    obtain_dep ⟨_,ap,⟨η,ηp,ηo⟩,qQ,aq,tag,bad⟩ := (guard a).mp h
    have sel : Nr_tag_value_d A k f ts z (a 0) := reads 0
    have xm : Nr_tag_value_d A k f tm (a 4) (a 5) := reads 1
    have rb : Nr_tag_value_d A k f te (a 6) (a 7) := reads 2
    have ob : Nr_tag_value_d A k f th (a 3) (a 8) := reads 3
    have je := nr_tag_value_unique_l ext ref ff sel select
    have pe := ref.function.2.2 j (ref.function.bound_l jp).1 (a 1) (ref.function.bound_l ap).2
      p (ref.function.bound_l jp).2 (je ▸ ap) jp
    have oe : a 2 = (e 20).val := ηo.symm.trans
      (congrArg (fun w : Rt_env ω 23 => (w 20).val) (rt_env_inj_l (pe ▸ ηp) ep))
    have ix := (readH (a 4) (ref.function.bound_l aq).1 (a 5)).mpr xm
    have xq := owned aq ix
    have xw : M.mem (a 5) ω := by
      obtain_dep ⟨_,_,r⟩ := xm
      exact (ff.bound_l r).2
    exact bad ((nr_edge_eq_l ext ref ff g readR xw (e 20).property (oe ▸ tag) rb).trans
      ((iso.member (a 5) (iso.function.bound_l xq).1 (e 20).val (iso.function.bound_l slot).1
        (a 3) (iso.function.bound_l xq).2 O (iso.function.bound_l slot).2 xq slot).trans
        (nr_bit_eq_l ext ref ff bits qQ ob).symm))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryHeightRead
