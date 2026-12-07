import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankWitness

/-! # 坏历史根公式和下降秩共用的实际禁止词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 根记录及其数字下降秩共同装入一个实数。两类失败在同一有限词空间中分离，
    通过全部检验的表回读出原根检验和实际秩图。 -/
theorem il_bad_rank_program_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω z A E S k L one dt rt ρ I J P Q : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (iw : M.MemberSubset I ω) (ρw : M.mem ρ ω)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (t : M.Domain) (l : Nr_trace M il_bad_query_m)
    (distinct : (dt :: rt :: (nr_tags_l M il_bad_query_m t l ++ [ρ])).Nodup)
    (tw : ∀ s ∈ dt :: rt :: nr_tags_l M il_bad_query_m t l, M.mem s ω) :
    ∃ B, M.MemberSubset B L ∧ ∀ D R, M.MemberSubset D ω → M.MemberSubset R (X 1) →
      ∀ (e : Rt_env ω 23) p, Rt_tuple_d (fun i => (e i).val) p →
        ((Il_bad_number_d (kpair_interpretation_l M ext pair) D R (e (Fin.last 22).castSucc).val
          (fun i => (e i.castSucc.castSucc).val) ∧ ∃ G, Il_rank_num_d D R I J G) ↔
          ∃ f, Fn0_d ω ω f ∧ Af_avoid_d B f ∧ Nr_bits_read_d A k f one ω dt D ∧
            Nr_bits_read_d A k f one (X 1) rt R ∧ Nr_tag_value_d A k f t p one) := by
  let K := kpair_interpretation_l M ext pair
  let program := nr_program_m ω A k one dt rt X il_bad_query_m t l
  let ranks := il_rank_rules_m ω A k I J dt rt ρ one
  have hd : 1 ≤ d := by omega
  have ρkeys p r (pw : M.mem p ω) (c : KPair_d M r ρ p) : M.mem r A :=
    keys 0 (Nat.zero_le _) ρ p r ρw (grid.start.symm ▸ pw) c
  obtain_dep ⟨_,_,rootPass,rootRead⟩ := il_bad_rules_l ext sep pair hw ord words ew ref ωA grid depth rows keys
    (tw dt (.head _)) (tw rt (.tail _ (.head _))) t l (fun s hs => tw s (.tail _ (.tail _ hs)))
  obtain_dep ⟨B,sub,pass⟩ := af_rules_forbidden_l ext sep hw ord words (program++ranks)
  refine ⟨B,sub,fun D R dw rw e p ep => ?_⟩
  have total := il_rank_total_l (D := D) (R := R) (E := I) (S := J) ext sep K.total ord zw dw iw prodω
  constructor
  · rintro ⟨root,rk⟩
    obtain ⟨F,hF⟩ := total.mp rk
    have eq : (fun i : Fin 23 => (e i.castSucc).val) =
        Fin.lastCases (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]
    have h : nr_eval_d ω D R il_bad_query_m e := by
      unfold nr_eval_d
      rw [eq]
      exact (il_bad_query_l K dw).mpr root
    obtain ⟨T,truth⟩ := nr_truth_table_l ext sep grid il_bad_query_m
    obtain ⟨c,hc⟩ := nr_trace_exists_l ext sep K.total ord zw grid il_bad_query_m truth
    let rankColumn : Nr_column M := ⟨ρ,ω,F⟩
    obtain_dep ⟨f,ff,dom,edge,store,extra,ok⟩ := nr_program_pack_l ext sep K.total ord zw ow ne ew ref ωA
      prodA prodω grid hd rows keys il_bad_query_m t l T c depth tw [rankColumn]
      (fun b hb => (List.mem_singleton.mp hb).symm ▸ hF.1)
      (fun b hb => (List.mem_singleton.mp hb).symm ▸ ρkeys) distinct hc
    have check := (il_rank_rules_l ext ωA (rows 1 hd) grid dw ff hF.1 ow dom edge
      (extra rankColumn (.head _))).mpr hF.2
    have all := (pass f ff).mpr (fun r hr => (List.mem_append.mp hr).elim (ok r) (check r))
    have pX := (grid.rows_l 23 p).mpr ⟨e,ep,trivial⟩
    exact_pack ⟨f,ff,all,dom,edge,(nr_stores_root_l il_bad_query_m store p pX).mpr ((truth.read_l e ep).mpr h)⟩
  · rintro ⟨f,ff,ok,dom,edge,root⟩
    have all := (pass f ff).mp ok
    have okRoot := (rootPass f ff).mpr (fun r hr => all r (List.mem_append_left _ hr))
    obtain_dep ⟨D',R',_,hD,hR,readRoot⟩ := rootRead f ff okRoot
    have dEq : D' = D := ext.eq_of_same_members _ _ fun x =>
      (hD x).trans ⟨fun ⟨xw,h⟩ => (dom x xw).mp h,fun h => ⟨dw x h,(dom x (dw x h)).mpr h⟩⟩
    have rEq : R' = R := ext.eq_of_same_members _ _ fun p =>
      (hR p).trans ⟨fun ⟨pX,h⟩ => (edge p pX).mp h,fun h => ⟨rw p h,(edge p (rw p h)).mpr h⟩⟩
    subst D' R'
    obtain_dep ⟨F,ffr,rankRead⟩ := nr_function_column_l ext sep K.total ew ref ff ρkeys prodω
    have checks := (il_rank_rules_l ext ωA (rows 1 hd) grid dw ff ffr ow dom edge
      (fun x hx a => (rankRead x hx a).symm)).mp (fun r hr => all r (List.mem_append_right _ hr))
    exact ⟨(readRoot e p ep).mp root,total.mpr ⟨F,ffr,checks⟩⟩

end YesMetaZFC.SetTheory.Pmax
