import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryReal
import YesMetaZFC.Model.SetTheory.Relations.NumericCertificate
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramWords
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramPack
import YesMetaZFC.Model.SetTheory.Relations.NumericLayout

section _merged_0_RelationHistoryFormula
/-! # 坏历史根检验的逐子式证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 实际根公式成立恰好等价于根行取真并通过全部局部检查。
    真值表和证人图只用旧乘积、配对和有界分离。 -/
theorem il_bad_trace_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω z D R o : M.Domain} {v : Fin 22 → M.Domain} {X Y : Nat → M.Domain}
    (ord : M.IsOrdinal ω) (zw : M.mem z ω) (grid : Nr_grid_d ω X Y)
    (sub : M.MemberSubset D ω) (oD : M.mem o D) (typed : ∀ i, M.mem (v i) D) :
    Il_bad_number_d (kpair_interpretation_l M ext pair) D R o v ↔
      ∃ (p T : M.Domain) (c : Nr_trace M il_bad_query_m),
        Rt_tuple_d (Fin.lastCases z (Fin.lastCases o v)) p ∧
        c.check_d ω D R X il_bad_query_m T ∧ M.mem p T := by
  let I := kpair_interpretation_l M ext pair
  let e : Rt_env ω 23 := Fin.lastCases ⟨z,zw⟩
    (Fin.lastCases ⟨o,sub o oD⟩ (fun i => ⟨v i,sub (v i) (typed i)⟩))
  have code : (fun i => (e i).val) = Fin.lastCases z (Fin.lastCases o v) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [e,Fin.lastCases_last]
    · simp only [e,Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]
  have eval : (fun i => (e i.castSucc).val) = Fin.lastCases o v := by
    funext i
    exact (congrFun code i.castSucc).trans (Fin.lastCases_castSucc i)
  have root : nr_eval_d ω D R il_bad_query_m e ↔ Il_bad_number_d I D R o v := by
    unfold nr_eval_d
    rw [eval]
    exact il_bad_query_l I sub
  constructor
  · intro h
    obtain_dep ⟨p,_,ep⟩ := grid.row_exists_l I.total e
    obtain ⟨T,t⟩ := nr_truth_table_l ext sep grid il_bad_query_m
    obtain ⟨c,hc⟩ := nr_trace_exists_l ext sep I.total ord zw grid il_bad_query_m t
    exact_pack ⟨p,T,c,code ▸ ep,hc,(t.read_l e ep).mpr (root.mpr h)⟩
  · rintro ⟨p,T,c,ep,hc,pt⟩
    exact root.mp ((nr_trace_read_l I.total grid il_bad_query_m hc e (code.symm ▸ ep)).mp pt)

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryFormula

section _merged_1_RelationHistoryRules
/-! # 坏历史根公式的整份局部禁止词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 实际坏历史根公式的所有节点共用一棵检验树。
    通过检验的全长表确定实际数字载体和边，任何取真的根行通过原坏历史根检验。 -/
theorem il_bad_rules_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω A E S k L one dt rt : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (dtw : M.mem dt ω) (rtw : M.mem rt ω) (t : M.Domain) (c : Nr_trace M il_bad_query_m)
    (tw : ∀ s ∈ nr_tags_l M il_bad_query_m t c, M.mem s ω) :
    ∃ B, M.MemberSubset B L ∧
      (∀ f, Fn0_d ω ω f →
        (Af_avoid_d B f ↔ ∀ r ∈ nr_program_m ω A k one dt rt X il_bad_query_m t c, ¬ r.reject_d f)) ∧
      ∀ f, Fn0_d ω ω f → Af_avoid_d B f →
        ∃ D R, M.MemberSubset D ω ∧
          (∀ x, M.mem x D ↔ M.mem x ω ∧ Nr_tag_value_d A k f dt x one) ∧
          (∀ p, M.mem p R ↔ M.mem p (X 1) ∧ Nr_tag_value_d A k f rt p one) ∧
          ∀ (e : Rt_env ω 23) p, Rt_tuple_d (fun i => (e i).val) p →
            (Nr_tag_value_d A k f t p one ↔ Il_bad_number_d (kpair_interpretation_l M ext pair) D R
              (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val)) := by
  let I := kpair_interpretation_l M ext pair
  have d₁ : 1 ≤ d := by omega
  obtain_dep ⟨B,sub,pass,read⟩ := nr_program_words_l ext sep I.total hw ord words ew ref ωA grid d₁
    rows keys dtw rtw il_bad_query_m t c depth tw
  refine ⟨B,sub,pass,fun f ff hf => ?_⟩
  obtain_dep ⟨D,R,dw,hD,hR,root⟩ := read f ff hf
  refine_pack ⟨D,R,dw,hD,hR,fun e p ep => (root e p ep).trans ?_⟩
  have eq : (fun i : Fin 23 => (e i.castSucc).val) =
      Fin.lastCases (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
  unfold nr_eval_d
  rw [eq]
  exact il_bad_query_l I dw

/-- 同一份禁止词对任意候选载体、边图和根赋值有效。
    正向把已有实际证书装成单一全长表，反向逐点恢复同一载体和边。 -/
theorem il_bad_rules_exact_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω z A E S k L one dt rt P Q : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (t : M.Domain) (l : Nr_trace M il_bad_query_m)
    (distinct : (dt :: rt :: nr_tags_l M il_bad_query_m t l).Nodup)
    (tw : ∀ s ∈ dt :: rt :: nr_tags_l M il_bad_query_m t l, M.mem s ω) :
    ∃ B, M.MemberSubset B L ∧ ∀ D R, M.MemberSubset D ω → M.MemberSubset R (X 1) →
      ∀ (e : Rt_env ω 23) p, Rt_tuple_d (fun i => (e i).val) p →
        (Il_bad_number_d (kpair_interpretation_l M ext pair) D R (e (Fin.last 22).castSucc).val
          (fun i => (e i.castSucc.castSucc).val) ↔
          ∃ f, Fn0_d ω ω f ∧ Af_avoid_d B f ∧ Nr_bits_read_d A k f one ω dt D ∧
            Nr_bits_read_d A k f one (X 1) rt R ∧ Nr_tag_value_d A k f t p one) := by
  let I := kpair_interpretation_l M ext pair
  have hd : 1 ≤ d := by omega
  obtain_dep ⟨B,sub,pass,read⟩ := il_bad_rules_l ext sep pair hw ord words ew ref ωA grid depth rows keys
    (tw dt (.head _)) (tw rt (.tail _ (.head _))) t l (fun s hs => tw s (.tail _ (.tail _ hs)))
  refine ⟨B,sub,fun D R dw rw e p ep => ⟨?_,?_⟩⟩
  · intro root
    have eq : (fun i : Fin 23 => (e i.castSucc).val) =
        Fin.lastCases (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]
    have h : nr_eval_d ω D R il_bad_query_m e := by
      unfold nr_eval_d
      rw [eq]
      exact (il_bad_query_l I dw).mpr root
    obtain ⟨T,truth⟩ := nr_truth_table_l ext sep grid il_bad_query_m
    obtain ⟨c,hc⟩ := nr_trace_exists_l ext sep I.total ord zw grid il_bad_query_m truth
    obtain_dep ⟨f,ff,dom,edge,store,_,ok⟩ := nr_program_pack_l ext sep I.total ord zw ow ne ew ref ωA
      prodA prodω grid hd rows keys il_bad_query_m t l T c depth tw []
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (by simpa only [List.map_nil,List.append_nil] using distinct) hc
    have pX := (grid.rows_l 23 p).mpr ⟨e,ep,trivial⟩
    exact_pack ⟨f,ff,(pass f ff).mpr ok,dom,edge,
      (nr_stores_root_l il_bad_query_m store p pX).mpr ((truth.read_l e ep).mpr h)⟩
  · rintro ⟨f,ff,ok,dom,edge,root⟩
    obtain_dep ⟨D',R',_,hD,hR,readRoot⟩ := read f ff ok
    have dEq : D' = D := ext.eq_of_same_members _ _ fun x =>
      (hD x).trans ⟨fun ⟨xw,h⟩ => (dom x xw).mp h,fun h => ⟨dw x h,(dom x (dw x h)).mpr h⟩⟩
    have rEq : R' = R := ext.eq_of_same_members _ _ fun p =>
      (hR p).trans ⟨fun ⟨pX,h⟩ => (edge p pX).mp h,fun h => ⟨rw p h,(edge p (rw p h)).mpr h⟩⟩
    subst D' R'
    exact (readRoot e p ep).mp root

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryRules
