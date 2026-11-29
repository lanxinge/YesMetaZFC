import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankWitness
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryExtRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchorRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRootRules
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySlotRules

/-! # 固定参数与秩界下的坏历史共同检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

def Il_archive_record_d (K : kpair_convention_l.Interpretation M) (ω P I J E S : M.Domain)
    (slots : (Fin 22 → M.Domain) → M.Domain → Prop) : Prop :=
  ∃ (D R : M.Domain) (e : Rt_env ω 23),
    M.MemberSubset D ω ∧ M.MemberSubset R P ∧
    (∀ i : Fin 23, M.mem (e i.castSucc).val D) ∧
    Il_bad_number_d K D R (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) ∧
    Wc_ext_d D R ∧ (∃ F, Il_rank_num_d D R I J F) ∧
    ∃ H, Il_anchor0_d E S D R H ∧ slots (fun i => (e i.castSucc.castSucc).val) H

/-- 候选档案的根及全部字段均由候选本身给出。固定的只有原参数编号和公共秩域。 -/
def Il_bad_archive_d (K : kpair_convention_l.Interpretation M) (ω P I J E S : M.Domain)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) : Prop :=
  Il_archive_record_d K ω P I J E S (fun v H => ∀ q ∈ fixed, Rd_entry_d q.2.val (v q.1) H)

structure Il_archive_layout (M : Structure.{u}) {n : Nat} (φ : Nr_formula n) where
  domainTag : M.Domain
  edgeTag : M.Domain
  rootTag : M.Domain
  children : Nr_trace M φ
  rankTag : M.Domain
  extTag : M.Domain
  matchTag : M.Domain
  coverTag : M.Domain
  selectTag : M.Domain

def Il_archive_layout.tags_m {n} {φ : Nr_formula n} (b : Il_archive_layout M φ) : List M.Domain :=
  b.domainTag :: b.edgeTag :: (nr_tags_l M φ b.rootTag b.children ++
    [b.rankTag,b.extTag,b.matchTag,b.coverTag,b.selectTag])

def il_archive_rules_for_m (ω A k I J E S z one : M.Domain) (X : Nat → M.Domain)
    {φ : Nr_formula 23} (b : Il_archive_layout M φ)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) : List (Af_rule M) :=
  nr_program_m ω A k one b.domainTag b.edgeTag X φ b.rootTag b.children ++
    (il_rank_rules_m ω A k I J b.domainTag b.edgeTag b.rankTag one ++
    ([il_ext_rule_m ω A k b.domainTag b.edgeTag b.extTag one] ++
    (il_anchor_rules_m ω A k E S b.matchTag b.coverTag b.domainTag b.edgeTag one ++
    (il_root_rules_m A k (X 23) b.selectTag z b.rootTag one ++
    ((List.finRange 23).map (fun i => il_slot_rule_m i.castSucc false ω A k (X 23) b.selectTag z b.domainTag z one) ++
    fixed.map (fun q => il_slot_rule_m q.1.castSucc.castSucc true ω A k (X 23) b.selectTag z b.matchTag q.2.val one))))))

def il_archive_rules_m (ω A k I J E S z one : M.Domain) (X : Nat → M.Domain)
    (b : Il_archive_layout M il_bad_query_m)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) : List (Af_rule M) :=
  il_archive_rules_for_m ω A k I J E S z one X b fixed

theorem il_archive_layout_l (ext : Extensional M) {ω : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) :
    ∃ b : Il_archive_layout M il_bad_query_m, b.tags_m.Nodup ∧ ∀ s ∈ b.tags_m, M.mem s ω := by
  obtain ⟨dt,rt,t,l,tags,len,distinct,tagω⟩ := nr_layout_exists_l ext hw ord il_bad_query_m 5
  rcases tags with _ | ⟨ρ,_ | ⟨tx,_ | ⟨tm,_ | ⟨tg,_ | ⟨ts,tail⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at len
  all_goals try omega
  have tail0 : tail = [] := List.length_eq_zero_iff.mp (by omega)
  subst tail
  exact ⟨⟨dt,rt,t,l,ρ,tx,tm,tg,ts⟩,distinct,tagω⟩

/-- 所选根、匹配列与原子边列在同一个全长实数中的实际读值。 -/
structure Il_archive_branch_d (ω A k E z one f D R H : M.Domain) (X : Nat → M.Domain)
    {φ : Nr_formula 23} (b : Il_archive_layout M φ) (e : Rt_env ω 23) : Prop where
  domain : Nr_bits_read_d A k f one ω b.domainTag D
  edges : Nr_bits_read_d A k f one (X 1) b.edgeTag R
  matching : ∀ i, M.mem i E → ∀ x, Rd_entry_d i x H ↔ Nr_tag_value_d A k f b.matchTag i x
  root : ∃ j p, Nr_tag_value_d A k f b.selectTag z j ∧ M.mem p (X 23) ∧
    Rd_entry_d j p k ∧ Rt_tuple_d (fun l => (e l).val) p

structure Il_archive_data_d (ω P I J E S D R H : M.Domain) (φ : Nr_formula 23)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) (e : Rt_env ω 23) : Prop where
  carrier : M.MemberSubset D ω
  bound : M.MemberSubset R P
  typed : ∀ i : Fin 23, M.mem (e i.castSucc).val D
  query : nr_eval_d ω D R φ e
  extensional : Wc_ext_d D R
  rank : ∃ F, Il_rank_num_d D R I J F
  matching : Il_anchor0_d E S D R H
  slots : ∀ q ∈ fixed, Rd_entry_d q.2.val (e q.1.castSucc.castSucc).val H

theorem il_archive_scan_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {φ : Nr_formula 23} {ω z one A E S k I J L P Q : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (iw : M.MemberSubset I ω)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + φ.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E}))
    (b : Il_archive_layout M φ) (tagω : ∀ s ∈ b.tags_m, M.mem s ω) :
    (∀ D R H e, Il_archive_data_d ω (X 1) I J E S D R H φ fixed e →
      ∀ more : List (Nr_column M),
        (b.tags_m ++ more.map Nr_column.tag).Nodup →
        (∀ a ∈ more, Fn0_d a.source ω a.graph) →
        (∀ a ∈ more, ∀ p r, M.mem p a.source → KPair_d M r a.tag p → M.mem r A) →
        ∃ f, Fn0_d ω ω f ∧ (∀ r ∈ il_archive_rules_for_m ω A k I J E S z one X b fixed, ¬ r.reject_d f) ∧
          Il_archive_branch_d ω A k E z one f D R H X b e ∧ Nr_columns_read_d A k f more) ∧
    ∀ f, Fn0_d ω ω f → (∀ r ∈ il_archive_rules_for_m ω A k I J E S z one X b fixed, ¬ r.reject_d f) →
      ∃ D R H e, Il_archive_data_d ω (X 1) I J E S D R H φ fixed e ∧
        Il_archive_branch_d ω A k E z one f D R H X b e := by
  classical
  let K := kpair_interpretation_l M ext pair
  have d₁ : 1 ≤ d := by omega
  have d₂₃ : 23 ≤ d := by omega
  rcases b with ⟨dt,rt,t,l,ρ,tx,tm,tg,ts⟩
  have tw s (hs : s ∈ dt :: rt :: nr_tags_l M φ t l) : M.mem s ω := by
    rcases List.mem_cons.mp hs with h | hs
    · exact tagω s (h ▸ .head _)
    · rcases List.mem_cons.mp hs with h | hs
      · exact tagω s (h ▸ .tail _ (.head _))
      · exact tagω s (.tail _ (.tail _ (List.mem_append_left _ hs)))
  have keyω {s} (sω : M.mem s ω) p r (pw : M.mem p ω) (c : KPair_d M r s p) : M.mem r A :=
    keys 0 (Nat.zero_le _) s p r sω (grid.start.symm ▸ pw) c
  have keybox {s} (sω : M.mem s ω) p r (hp : M.mem p (X 1)) (c : KPair_d M r s p) : M.mem r A :=
    keys 1 d₁ s p r sω hp c
  have tailω s (hs : s ∈ [ρ,tx,tm,tg,ts]) : M.mem s ω :=
    tagω s (.tail _ (.tail _ (List.mem_append_right _ hs)))
  have kd := keyω (tw dt (.head _))
  have kr := keybox (tw rt (.tail _ (.head _)))
  have kρ := keyω (tailω ρ (.head _))
  have kx := keybox (tailω tx (.tail _ (.head _)))
  have km := keyω (tailω tm (.tail _ (.tail _ (.head _))))
  have kg := keybox (tailω tg (.tail _ (.tail _ (.tail _ (.head _)))))
  have ks := keyω (tailω ts (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have kt := keys 23 d₂₃ t
  have tw₀ : M.mem t ω := tw t (.tail _ (.tail _ (Nr_trace.root_tag_l φ t l)))
  have kt' p r (hp : M.mem p (X 23)) (c : KPair_d M r t p) := kt p r tw₀ hp c
  let program := nr_program_m ω A k one dt rt X φ t l
  let ranks := il_rank_rules_m ω A k I J dt rt ρ one
  let exts := il_ext_rule_m ω A k dt rt tx one
  let matching := il_anchor_rules_m ω A k E S tm tg dt rt one
  let root := il_root_rules_m A k (X 23) ts z t one
  let ds (i : Fin 23) := il_slot_rule_m i.castSucc false ω A k (X 23) ts z dt z one
  let fs (q : Fin 22 × {j : M.Domain // M.mem j E}) :=
    il_slot_rule_m q.1.castSucc.castSucc true ω A k (X 23) ts z tm q.2.val one
  let rules := program ++ (ranks ++ ([exts] ++ (matching ++ (root ++
    ((List.finRange 23).map ds ++ fixed.map fs)))))
  obtain ⟨B₀,_,passRoot,readRoot⟩ := nr_program_words_l ext sep K.total hw ord words ew ref ωA grid d₁ rows keys
    (tw dt (.head _)) (tw rt (.tail _ (.head _))) φ t l depth (fun s hs => tw s (.tail _ (.tail _ hs)))
  have all f :
      (∀ r ∈ rules, ¬ r.reject_d f) ↔
      (∀ r ∈ program, ¬ r.reject_d f) ∧ (∀ r ∈ ranks, ¬ r.reject_d f) ∧ ¬ exts.reject_d f ∧
      (∀ r ∈ matching, ¬ r.reject_d f) ∧ (∀ r ∈ root, ¬ r.reject_d f) ∧
      (∀ i, ¬ (ds i).reject_d f) ∧ ∀ q ∈ fixed, ¬ (fs q).reject_d f := by
    simp only [rules,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_map,
      List.mem_finRange,true_implies]
  have rootRow {f} (ff : Fn0_d ω ω f) :=
    il_root_rules_l (one := one) ext K.total ref ew ωA (rows 23 d₂₃) ff (ks z · zw) kt'
  have rankTotal {D R} (dw : M.MemberSubset D ω) :=
    il_rank_total_l (R := R) (S := J) ext sep K.total ord zw dw iw prodω
  have extTotal {D R} (dw : M.MemberSubset D ω) :=
    il_ext_witness_l (R := R) ext sep K.total ord zw dw grid.square_l (grid.witness 1)
  have anchorTotal {D R} (dw : M.MemberSubset D ω) :=
    il_anchor_total_l (R := R) (S := S) ext sep K.total ord zw ew dw grid.square_l (grid.witness 1)
  constructor
  · rintro D R H e ⟨dw,_,inside,rootEval,he,hr,hH,atFixed⟩ more distinct moreFn moreKeys
    obtain ⟨p,pX,ep⟩ := grid.row_exists_l K.total e
    obtain ⟨j,jE,jp⟩ := ref.onto p (rows 23 d₂₃ p pX)
    have jω := ew j jE
    obtain ⟨u,uω,uj⟩ : ∃ u, M.mem u ω ∧ u ≠ j := by
      by_cases h : z = j
      · exact ⟨one,ow,fun c => ne (h.trans c.symm)⟩
      · exact ⟨z,zw,h⟩
    obtain ⟨C,cC,code⟩ := nr_bit_values_l (T := ω) ext sep K.total uω jω uj prodω
    obtain ⟨F,hF⟩ := (rankTotal dw).mp hr
    obtain ⟨W,hW,wit⟩ := (extTotal dw).mp he
    obtain ⟨U,V,hU,hV,match',same⟩ := (anchorTotal dw).1 H hH
    obtain ⟨T,truth⟩ := nr_truth_table_l ext sep grid φ
    obtain ⟨c,hc⟩ := nr_trace_exists_l ext sep K.total ord zw grid φ truth
    let a : Nr_column M := ⟨ρ,ω,F⟩
    let b : Nr_column M := ⟨tx,X 1,W⟩
    let m : Nr_column M := ⟨tm,ω,U⟩
    let g : Nr_column M := ⟨tg,X 1,V⟩
    let s : Nr_column M := ⟨ts,ω,C⟩
    obtain ⟨f,ff,dom,edge,store,extra,ok⟩ := nr_program_pack_l ext sep K.total ord zw ow ne ew ref ωA
      prodA prodω grid d₁ rows keys φ t l T c depth tw ([a,b,m,g,s] ++ more)
      (by simpa only [List.cons_append,List.nil_append,List.forall_mem_cons] using
        And.intro hF.1 ⟨hW,hU,hV,cC,moreFn⟩)
      (by simpa only [List.cons_append,List.nil_append,List.forall_mem_cons] using
        And.intro kρ ⟨kx,km,kg,ks,moreKeys⟩)
      (by simpa only [Il_archive_layout.tags_m,List.map_append,List.cons_append,List.append_assoc,List.nil_append,
        List.map_cons,a,b,m,g,s] using distinct) hc
    have fa := extra a (.head _)
    have fb := extra b (.tail _ (.head _))
    have fm := extra m (.tail _ (.tail _ (.head _)))
    have fg := extra g (.tail _ (.tail _ (.tail _ (.head _))))
    have fc := extra s (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have select : Nr_tag_value_d A k f ts z j := (fc z zw j).mpr ((code z zw).mpr zw)
    have trueRoot := (nr_stores_root_l φ store p pX).mpr ((truth.read_l e ep).mpr rootEval)
    have matchRead i (hi : M.mem i E) x : Rd_entry_d i x H ↔ Nr_tag_value_d A k f tm i x :=
      (same i x hi).symm.trans (fm i (ew i hi) x).symm
    refine ⟨f,ff,(all f).mpr ⟨ok,?_,?_,?_,?_,?_,?_⟩,
      ⟨dom,edge,matchRead,j,p,select,pX,jp,ep⟩,fun col hc => extra col (List.mem_append_right _ hc)⟩
    · exact (il_rank_rules_l ext ωA (rows 1 d₁) grid dw ff hF.1 ow dom edge fa).mpr hF.2
    · exact (il_ext_rule_l ext K.total ref ew ωA (rows 1 d₁) grid dw ff hW ow dom edge fb kd kr).mpr wit
    · exact (il_anchor_rules_l ext K.total ref ew ew ωA (rows 1 d₁) grid dw ff hU hV ow dom edge fm fg kd kr).mpr match'
    · exact (rootRow ff).mpr ⟨j,p,select,pX,jp,trueRoot⟩
    · intro i
      have vw := (e i.castSucc).property
      exact (il_slot_rule_l ext K.total i.castSucc false ref ew ωA (rows 23 d₂₃) ff pX select jp ep
        (kd _ · vw)).mpr ((dom _ vw).mpr (inside i))
    · intro q hq
      have jw := ew _ q.2.property
      exact (il_slot_rule_l ext K.total q.1.castSucc.castSucc true ref ew ωA (rows 23 d₂₃) ff pX select jp ep
        (km _ · jw)).mpr ((fm _ jw _).mpr ((same _ _ q.2.property).mpr (atFixed q hq)))
  · intro f ff hf
    obtain ⟨passes,rk,ex,match',rt',domSlots,fixSlots⟩ := (all f).mp hf
    obtain ⟨D,R,dw,hD,hR,rootOK⟩ := readRoot f ff ((passRoot f ff).mpr passes)
    have rw : M.MemberSubset R (X 1) := fun p hp => ((hR p).mp hp).1
    have dom : Nr_bits_read_d A k f one ω dt D :=
      fun x hx => ⟨fun h => (hD x).mpr ⟨hx,h⟩,fun h => ((hD x).mp h).2⟩
    have edge : Nr_bits_read_d A k f one (X 1) rt R :=
      fun x hx => ⟨fun h => (hR x).mpr ⟨hx,h⟩,fun h => ((hR x).mp h).2⟩
    obtain ⟨j,p,select,pX,jp,pr⟩ := (rootRow ff).mp rt'
    obtain ⟨e,ep,-⟩ := (grid.rows_l 23 p).mp pX
    obtain ⟨F,hF,fa⟩ := nr_function_column_l ext sep K.total ew ref ff kρ prodω
    obtain ⟨W,hW,fb⟩ := nr_function_column_l ext sep K.total ew ref ff kx (grid.witness 1)
    obtain ⟨U,hU,fm⟩ := nr_function_column_l ext sep K.total ew ref ff km prodω
    obtain ⟨V,hV,fg⟩ := nr_function_column_l ext sep K.total ew ref ff kg (grid.witness 1)
    have rk' := (il_rank_rules_l ext ωA (rows 1 d₁) grid dw ff hF ow dom edge
      (fun p hp v => (fa p hp v).symm)).mp rk
    have ex' := (il_ext_rule_l ext K.total ref ew ωA (rows 1 d₁) grid dw ff hW ow dom edge
      (fun p hp v => (fb p hp v).symm) kd kr).mp ex
    have match'' := (il_anchor_rules_l ext K.total ref ew ew ωA (rows 1 d₁) grid dw ff hU hV ow dom edge
      (fun p hp v => (fm p hp v).symm) (fun p hp v => (fg p hp v).symm) kd kr).mp match'
    obtain ⟨H,hH,same⟩ := (anchorTotal dw).2 U V hU hV match''
    have matchRead i (hi : M.mem i E) x : Rd_entry_d i x H ↔ Nr_tag_value_d A k f tm i x :=
      (same i x hi).symm.trans (fm i (ew i hi) x)
    refine ⟨D,R,H,e,⟨dw,rw,?_,(rootOK e p ep).mp pr,(extTotal dw).mpr ⟨W,hW,ex'⟩,
      (rankTotal dw).mpr ⟨F,hF,rk'⟩,hH,?_⟩,⟨dom,edge,matchRead,j,p,select,pX,jp,ep⟩⟩
    · intro i
      have vw := (e i.castSucc).property
      exact (dom _ vw).mp ((il_slot_rule_l ext K.total i.castSucc false ref ew ωA (rows 23 d₂₃) ff pX select jp ep
        (kd _ · vw)).mp (domSlots i))
    · intro q hq
      have jw := ew _ q.2.property
      exact (same _ _ q.2.property).mp ((fm _ jw _).mpr
        ((il_slot_rule_l ext K.total q.1.castSucc.castSucc true ref ew ωA (rows 23 d₂₃) ff pX select jp ep
          (km _ · jw)).mp (fixSlots q hq)))

/-- 给定共同编号和有限拒绝语义，从同一实数双向读出全部候选数据。 -/
theorem il_bad_archive_checks_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, Pair_d M p x y)
    {ω z one A E S k I J L P Q B : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (iw : M.MemberSubset I ω)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E}))
    (b : Il_archive_layout M il_bad_query_m) (distinct : b.tags_m.Nodup) (tagω : ∀ s ∈ b.tags_m, M.mem s ω)
    (spec : ∀ u, M.mem u B ↔ M.mem u L ∧ ∃ r ∈ il_archive_rules_m ω A k I J E S z one X b fixed, r.reject_d u) :
    Il_bad_archive_d (kpair_interpretation_l M ext pair) ω (X 1) I J E S fixed ↔
      ∃ f, Fn0_d ω ω f ∧ Af_avoid_d B f := by
  have scan := il_archive_scan_l (J := J) ext sep pair hw ord zw ow ne words ew ref ωA iw prodA prodω
    grid depth rows keys fixed b tagω
  have eval {D R : M.Domain} (dw : M.MemberSubset D ω) (e : Rt_env ω 23) :
      nr_eval_d ω D R il_bad_query_m e ↔
        Il_bad_number_d (kpair_interpretation_l M ext pair) D R (e (Fin.last 22).castSucc).val
          (fun i => (e i.castSucc.castSucc).val) := by
    unfold nr_eval_d
    have eq : (fun i : Fin 23 => (e i.castSucc).val) =
        Fin.lastCases (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc]
    rw [eq]
    exact il_bad_query_l (kpair_interpretation_l M ext pair) dw
  constructor
  · rintro ⟨D,R,e,dw,rw,typed,h,ext',rk,H,anchor,slots⟩
    obtain ⟨f,ff,pass,_,_⟩ := scan.1 D R H e ⟨dw,rw,typed,(eval dw e).mpr h,ext',rk,anchor,slots⟩ []
      (by simpa using distinct) (by simp) (by simp)
    exact ⟨f,ff,(af_rules_avoid_l ext sep hw ord words spec ff).mpr pass⟩
  · rintro ⟨f,ff,pass⟩
    obtain ⟨D,R,H,e,⟨dw,rw,typed,h,ext',rk,anchor,slots⟩,_⟩ :=
      scan.2 f ff ((af_rules_avoid_l ext sep hw ord words spec ff).mp pass)
    exact ⟨D,R,e,dw,rw,typed,(eval dw e).mp h,ext',rk,H,anchor,slots⟩

end YesMetaZFC.SetTheory.Pmax
