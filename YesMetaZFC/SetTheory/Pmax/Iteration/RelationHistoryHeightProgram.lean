import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightRead
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveProgram

/-! # 固定根和长度的同一有限检查及实际序数关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

noncomputable def il_height_rules_m (ω A k I J E S z one t : M.Domain) (X : Nat → M.Domain)
    (b : Il_archive_layout M il_height_query_m) (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) :
    List (Af_rule M) :=
  il_height_edge_rule_m ω A (X 23) (X 1) k b.selectTag z b.matchTag b.edgeTag t one ::
    il_archive_rules_for_m ω A k I J E S z one X b fixed

theorem il_archive_extra_layout_l (ext : Extensional M) {ω : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal ω) (φ : Nr_formula 23) :
    ∃ (b : Il_archive_layout M φ) (t : M.Domain),
      (b.tags_m ++ [t]).Nodup ∧ ∀ s ∈ (b.tags_m ++ [t]), M.mem s ω := by
  obtain_dep ⟨dt,rt,r,l,tags,len,distinct,tagω⟩ := nr_layout_exists_l ext hw ord φ 6
  rcases tags with _ | ⟨ρ,_ | ⟨tx,_ | ⟨tm,_ | ⟨tg,_ | ⟨ts,_ | ⟨t,tail⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at len
  all_goals try omega
  have tail0 : tail = [] := List.length_eq_zero_iff.mp (by omega)
  subst tail
  exact ⟨⟨dt,rt,r,l,ρ,tx,tm,tg,ts⟩,t,by
    simpa only [Il_archive_layout.tags_m,List.cons_append,List.append_assoc,List.nil_append] using And.intro distinct tagω⟩

attribute [local irreducible] il_height_query_m

private theorem il_height_eval_l (K : M.Models KP) {ω D R : M.Domain}
    (dw : M.MemberSubset D ω) (e : Rt_env ω 23) {B F p : M.Domain} {w : Fin 22 → M.Domain}
    (iso : Wc_iso_d D R B F) (op : Rd_entry_d (e (Fin.last 22).castSucc).val p F)
    (edge : ∀ i, Rd_entry_d (e i.castSucc.castSucc).val (w i) F) :
    nr_eval_d ω D R il_height_query_m e ↔ Rt_tuple_d w p ∧ Il_height_cols_d K w := by
  unfold nr_eval_d
  have eq : (fun i : Fin 23 => (e i.castSucc).val) =
      Fin.lastCases (e (Fin.last 22).castSucc).val (fun i => (e i.castSucc.castSucc).val) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
  rw [eq]
  exact il_height_code_read_l K dw (iso.function.bound_l op).1 iso op edge

private theorem il_height_value_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω P I J θ h E S A k D R H : M.Domain} {fixed : List (Fin 22 × {j : M.Domain // M.mem j E})}
    {e : Rt_env ω 23} (rank : Wc_iso_d I J θ h) (ref : Wc_iso_d E S A k)
    (data : Il_archive_data_d ω P I J E S D R H il_height_query_m fixed e) :
    ∃ (B F : M.Domain) (w : Fin 22 → M.Domain), Wc_iso_d D R B F ∧ Cp0_d E D B H F k ∧
      Il_height_cols_d K w ∧ (∀ i, Rd_entry_d (e i.castSucc.castSucc).val (w i) F) ∧
      ∀ q ∈ fixed, ∀ a, Rd_entry_d q.2.val a k → w q.1 = a := by
  obtain_dep ⟨n,hn⟩ := data.rank
  obtain_dep ⟨_,_,g⟩ := hn.read_l K rank
  obtain_dep ⟨B,F,iso⟩ := wc_iso_exists_l K sep (g.wf_l K) data.extensional
  obtain_dep ⟨p,_,op⟩ := iso.function.2.1 _ (data.typed (Fin.last 22))
  obtain_dep ⟨w,entries⟩ := Classical.axiomOfChoice (fun i : Fin 22 => iso.function.2.1 _ (data.typed i.castSucc))
  have edge i := (entries i).2
  have vals i x a (ix : Rd_entry_d i x H) (ia : Rd_entry_d i a k) : Rd_entry_d x a F := by
    obtain_dep ⟨b,_,xb⟩ := iso.function.2.1 x (data.matching.1.bound_l ix).2
    exact (data.matching.read_l K sep ref iso i x a b ix ia xb) ▸ xb
  have sub : M.MemberSubset A B := by
    intro a aA
    obtain_dep ⟨i,iE,ia⟩ := ref.onto a aA
    obtain_dep ⟨x,_,ix⟩ := data.matching.1.2.1 i iE
    exact (iso.function.bound_l (vals i x a ix ia)).2
  refine_pack ⟨B,F,w,iso,⟨ref.function.mono_target_l sub,?_⟩,
    ((il_height_eval_l K data.carrier e iso op edge).mp data.query).2,edge,?_⟩
  · intro i iE
    obtain_dep ⟨x,xD,ix⟩ := data.matching.1.2.1 i iE
    obtain_dep ⟨a,aA,ia⟩ := ref.function.2.1 i iE
    exact_pack ⟨x,xD,a,sub a aA,ix,vals i x a ix ia,ia⟩
  · intro q hq a ia
    exact data.matching.read_l K sep ref iso _ _ _ _ (data.slots q hq) ia (edge q.1)

noncomputable def Il_height_bits_d (ω P J one O f : M.Domain) : Prop :=
  ∀ a b, M.mem a ω → M.mem b ω →
    (Rd_entry_d a b O ↔ ∃ i, Ab_address0_d P J a b i ∧ Rd_entry_d i one f)

noncomputable def Il_height_address_d (P J A k t : M.Domain) : Prop :=
  ∀ a b i, Ab_address0_d P J a b i ↔ ∃ p, M.mem p P ∧ KPair_d M p a b ∧ Nr_tag_coord_d A k t p i

/-- 传递锚上的真值编号决定程序的固定参数；两边的每个槽位都由同一实际图命中。 -/
theorem il_height_fixed_l {E S A k : M.Domain} (ref : Wc_iso_d E S A k)
    (want : List (Fin 22 × M.Domain)) (inside : ∀ q ∈ want, M.mem q.2 A) :
    ∃ fixed : List (Fin 22 × {j : M.Domain // M.mem j E}),
      (∀ q ∈ want, ∃ j : {j : M.Domain // M.mem j E}, (q.1,j) ∈ fixed ∧ Rd_entry_d j.val q.2 k) ∧
      ∀ q ∈ fixed, ∃ a, (q.1,a) ∈ want ∧ Rd_entry_d q.2.val a k := by
  obtain ⟨code,read⟩ : ∃ code : {q // q ∈ want} → {j : M.Domain // M.mem j E},
      ∀ q, Rd_entry_d (code q).val q.val.2 k := by
    refine Classical.axiomOfChoice (r := fun (q : {q // q ∈ want})
      (j : {j : M.Domain // M.mem j E}) => Rd_entry_d j.val q.val.2 k) ?_
    intro q
    obtain_dep ⟨j,jE,jq⟩ := ref.onto q.val.2 (inside q.val q.property)
    exact ⟨⟨j,jE⟩,jq⟩
  let fixed := want.attach.map (fun q => (q.val.1,code q))
  refine ⟨fixed,?_,?_⟩
  · intro q hq
    let p : {p // p ∈ want} := ⟨q,hq⟩
    exact ⟨code p,List.mem_map.mpr ⟨p,List.mem_attach _ p,rfl⟩,read p⟩
  · intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨p.val.2,p.property,read p⟩

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 一次选齐算术检查的标记与实际禁止词，随后对所有原历史复用。 -/
theorem il_height_forbidden_l {ω z one A E S k I₀ J₀ L : M.Domain} {X : Nat → M.Domain}
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω ω L)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E})) :
    ∃ (b : Il_archive_layout M il_height_query_m) (t B : M.Domain),
      (b.tags_m ++ [t]).Nodup ∧ (∀ s ∈ (b.tags_m ++ [t]), M.mem s ω) ∧
      ∀ u, M.mem u B ↔ M.mem u L ∧ ∃ r ∈ il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed, r.reject_d u := by
  have ord := hw.isOrdinal K
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have space u : M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u :=
    (words u).trans (exists_congr fun _ => and_congr_right fun _ => ⟨fn0_of_function_l K,fn0_function_l K⟩)
  obtain_dep ⟨b,t,dist,tags⟩ := il_archive_extra_layout_l Z.1 hw ord il_height_query_m
  obtain_dep ⟨B,spec,_⟩ := af_rules_forbidden_exact_l Z.1 sep hw ord space
    (il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed)
  exact_pack ⟨b,t,B,dist,tags,spec⟩

/-- 固定同一程序、原参数和自然数对地址。每条通过检查的枝都回读实际原史及精确序数边，
    有实际数字档案的每个序数边集也可逆向写进一条枝。 -/
theorem il_height_program_l {ω z one A E S k I₀ J₀ θ h L P B t : M.Domain} {X Y : Nat → M.Domain}
    (hw : M.IsOmega ω) (zw : M.mem z ω) (ow : M.mem one ω) (ne : z ≠ one)
    (words : ∀ u, M.mem u L ↔ ∃ n, M.mem n ω ∧ Fn0_d n ω u)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (iw : M.MemberSubset I₀ ω) (rank : Wc_iso_d I₀ J₀ θ h)
    (prodA : M.IsCartesianProduct I P A ω)
    (grid : Nr_grid_d ω X Y) {d : Nat} (depth : 23 + il_height_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (fixed : List (Fin 22 × {j : M.Domain // M.mem j E}))
    (b : Il_archive_layout M il_height_query_m) (distinct : (b.tags_m ++ [t]).Nodup)
    (tagω : ∀ s ∈ (b.tags_m ++ [t]), M.mem s ω)
    (spec : ∀ u, M.mem u B ↔ M.mem u L ∧ ∃ r ∈ il_height_rules_m ω A k I₀ J₀ E S z one t X b fixed, r.reject_d u) :
    ∃ J, M.IsSetFunctionFromTo I J (X 1) ω ∧ Il_height_address_d (X 1) J A k t ∧
      (∀ D R H B' F O e, Il_archive_data_d ω (X 1) I₀ J₀ E S D R H il_height_query_m fixed e →
        Wc_iso_d D R B' F → Cp0_d E D B' H F k → Rd_entry_d (e 20).val O F →
        ∃ f, Fn0_d ω ω f ∧ Af_avoid_d B f ∧ Il_height_bits_d ω (X 1) J one O f) ∧
      ∀ f, Fn0_d ω ω f → Af_avoid_d B f → ∃ w : Fin 22 → M.Domain, Il_height_cols_d K w ∧
        (∀ q ∈ fixed, ∀ a, Rd_entry_d q.2.val a k → w q.1 = a) ∧
        Il_height_bits_d ω (X 1) J one (w 20) f := by
  have ext := Z.1
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have pair : ∀ x y, ∃ p, Pair_d M p x y := KP.exists_pair K
  have ord := hw.isOrdinal K
  have d₁ : 1 ≤ d := by omega
  have d₂₃ : 23 ≤ d := by omega
  have tags s (hs : s ∈ b.tags_m) := tagω s (List.mem_append_left _ hs)
  have tw := tagω t (List.mem_append_right _ (.head _))
  have ew' : M.mem b.edgeTag ω := tags _ (.tail _ (.head _))
  have key t' q r (ht : t' = b.edgeTag ∨ t' = t) (hq : M.mem q (X 1)) (c : KPair_d M r t' q) :=
    keys 1 d₁ t' q r (ht.elim (· ▸ ew') (· ▸ tw)) hq c
  obtain_dep ⟨J,funJ,addr⟩ := il_height_address_l K ew ref (fun q r => key t q r (.inr rfl))
  have scans := il_archive_scan_l (J := J₀) ext sep pair hw ord zw ow ne words ew ref ωA iw prodA grid.square_l
    grid depth rows keys fixed b tags
  have pass {f} (ff : Fn0_d ω ω f) : Af_avoid_d B f ↔
      ¬ (il_height_edge_rule_m ω A (X 23) (X 1) k b.selectTag z b.matchTag b.edgeTag t one).reject_d f ∧
      (∀ r ∈ il_archive_rules_for_m ω A k I₀ J₀ E S z one X b fixed, ¬ r.reject_d f) := by
    simpa only [il_height_rules_m,List.forall_mem_cons] using af_rules_avoid_l ext sep hw ord words spec ff
  have edgeCheck {f D R B' F H O e} (ff : Fn0_d ω ω f)
      (branch : Il_archive_branch_d ω A k E z one f D R H X b e)
      (iso : Wc_iso_d D R B' F) (cp : Cp0_d E D B' H F k) (anchor : Il_anchor0_d E S D R H)
      (slot : Rd_entry_d (e 20).val O F) :
      ¬ (il_height_edge_rule_m ω A (X 23) (X 1) k b.selectTag z b.matchTag b.edgeTag t one).reject_d f ↔
        Nr_bits_read_d A k f one (X 1) t O := by
    obtain_dep ⟨j,p,select,pP,jp,ep⟩ := branch.root
    exact il_height_edge_rule_l ext (I).total grid ref ew ωA (rows 23 d₂₃) (rows 1 d₁) key ff
      select jp pP ep iso slot anchor cp branch.matching branch.edges
  have exactBit {f O} (bits : Nr_bits_read_d A k f one (X 1) t O) (a c : M.Domain)
      (aw : M.mem a ω) (cw : M.mem c ω) :
      Rd_entry_d a c O ↔ ∃ i, Ab_address0_d (X 1) J a c i ∧ Rd_entry_d i one f := by
    constructor
    · rintro ⟨p,tag,hp⟩
      have pQ := (grid.square_l p).mpr ⟨a,aw,c,cw,tag⟩
      obtain_dep ⟨i,coord,e⟩ := (bits p pQ).mpr hp
      exact ⟨i,(addr a c i).mpr ⟨p,pQ,tag,coord⟩,e⟩
    · rintro ⟨i,ai,ei⟩
      obtain_dep ⟨p,pQ,tag,coord⟩ := (addr a c i).mp ai
      exact ⟨p,tag,(bits p pQ).mp ⟨i,coord,ei⟩⟩
  refine ⟨J,funJ,addr,?_,?_⟩
  · intro D R H B' F O e data iso cp slot
    obtain_dep ⟨g,gg,read⟩ := nr_bit_values_l (T := O) ext sep (I).total zw ow ne (grid.witness 1)
    let col : Nr_column M := ⟨t,X 1,g⟩
    obtain_dep ⟨f,ff,ok,branch,cols⟩ := scans.1 D R H e data [col] distinct
      (by simpa only [List.forall_mem_singleton] using gg)
      (by intro c hc p r hp hr; obtain rfl := List.mem_singleton.mp hc; exact key t p r (.inr rfl) hp hr)
    have bits : Nr_bits_read_d A k f one (X 1) t O :=
      fun p hp => (cols col (.head _) p hp one).trans (read p hp)
    exact ⟨f,ff,(pass ff).mpr ⟨(edgeCheck ff branch iso cp data.matching slot).mpr bits,ok⟩,exactBit bits⟩
  · intro f ff good
    obtain_dep ⟨check,ok⟩ := (pass ff).mp good
    obtain_dep ⟨D,R,H,e,data,branch⟩ := scans.2 f ff ok
    obtain_dep ⟨B',F,w,iso,cp,hist,slots,agree⟩ := il_height_value_l K (ZF.separates_l Z) rank ref data
    have bits := (edgeCheck ff branch iso cp data.matching (slots 20)).mp check
    exact ⟨w,hist,agree,exactBit bits⟩

end YesMetaZFC.SetTheory.Pmax
