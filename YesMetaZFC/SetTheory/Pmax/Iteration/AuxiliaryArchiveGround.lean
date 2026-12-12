import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryRankBudget
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveGround
import YesMetaZFC.Model.SetTheory.Relations.NumericKeyBound
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryShared
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveImage
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveReindex
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveCollapse
import YesMetaZFC.Model.Forcing.Extension.WeakZFC

section _merged_0_AuxiliaryGroundFrame
/-! # 原赋值上的可检验辅助坍缩规格 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u w
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Il_aux_collapse_d / il_aux_collapse_m (ω θ A P X B R) in M using ext :=
  ⟪Formula.satisfies_isTransitive_iff(A) ∧
    (∀ p, p ∈ P ↔ ∃ i ∈ ω, ∃ j ∈ ω, kpair0_sat_l(p,i,j)) ∧
    (∀ p, p ∈ X ↔ p ∈ θ ∨ p ∈ A) ∧
    (∀ p, p ∈ B ↔ ∃ n ∈ ω, fn0_sat_l(n,X,p)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,R) ↔ p ∈ B ∧ q ∈ B ∧ q ⊆ p)⟫

/-- 原顺序用实际反向包含定义；空条件域外的排除值就是条件集合本身。 -/
theorem il_aux_collapse_order_l (kp : M.Models KP) {ω θ A P X B R : M.Domain}
    (h : Il_aux_collapse_d ω θ A P X B R) :
    Fseq_space_d (kp_pair_l kp) ω X B ∧ Cond_order_d M B R B ∧
      ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := by
  let order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := h.2.2.2.2
  refine ⟨fun p => (h.2.2.2.1 p).trans (exists_congr fun n => and_congr_right fun _ =>
    ⟨fn0_function_l kp,fn0_of_function_l kp⟩),⟨?_,?_,?_⟩,order⟩
  · exact fun p hp => (order p p).mpr ⟨hp,hp,fun _ h => h⟩
  · intro p q r hp _ hr pq qr
    exact (order p r).mpr ⟨hp,hr,fun x hx => ((order p q).mp pq).2.2 x (((order q r).mp qr).2.2 x hx)⟩
  · intro p _ pB
    exact (KP.mem_irrefl_d kp B ((order p B).mp pB).2.1).elim

noncomputable def il_archive_key_depth_m : Nat := 23 + il_bad_query_m.height_l

theorem il_archive_key_depth_l : 23 + il_bad_query_m.height_l ≤ il_archive_key_depth_m :=
  Nat.le_refl (23 + il_bad_query_m.height_l)

attribute [irreducible] il_archive_key_depth_m

/-- 原参数以外的八个坐标依次是传递锚、数字平方、三个秩界、坍缩域、条件和顺序。 -/
noncomputable def Il_ground_frame_d {n} (ω : Fin n) (a : Fin n → M.Domain) (v : Fin 8 → M.Domain) : Prop :=
  Il_aux_collapse_d (a ω) (v 4) (v 0) (v 1) (v 5) (v 6) (v 7) ∧
    Il_archive_budget_d (v 0) (v 2) (v 3) (v 4) ∧
    Nr_pair_tower_d (a ω) (il_archive_key_depth_m+2) (v 0) ∧
    ∀ i, M.mem (a i) (v 0)

set_option maxRecDepth 4096 in
/-- 原参数决定所需闭性。所有通过规格的见证都能用于同一档案真值比较。 -/
theorem il_ground_frame_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (local_rank : Il_local_rank_d (M := M))
    {n} (ω : Fin n) (a : Fin n → M.Domain) (hw : M.IsOmega (a ω)) :
    ∃ v, Il_ground_frame_d ω a v := by
  obtain_dep ⟨D,hD⟩ := kp_finite_cover_l kp (List.ofFn a)
  obtain_dep ⟨A₀,_,_,dA,tr,_,_,_⟩ := local_rank D
  obtain_dep ⟨A,trA,inc,tower⟩ := nr_pair_tower_exists_l kp power tr (hw.isOrdinal kp).transitive
    (il_archive_key_depth_m+2)
  have aA i : M.mem (a i) A := inc _ (tr D dA _ (hD _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2)
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l kp (a ω) (a ω)
  obtain_dep ⟨ν,μ,θ,budget⟩ := il_archive_budget_exists_l kp sep local_rank hw A
  obtain_dep ⟨X,hX⟩ := KP.exists_unionOfTwo kp θ A
  obtain_dep ⟨B,R,space,_,order⟩ := wfc_order_l kp (X := X) power hw
  let v : Fin 8 → M.Domain := fun i => [A,P,ν,μ,θ,X,B,R].get i
  exact ⟨v,⟨trA,prod,hX,fun p => (space p).trans (exists_congr fun n => and_congr_right fun _ =>
    ⟨fn0_of_function_l kp,fn0_function_l kp⟩),order⟩,budget,tower,aA⟩

/-- 档案谓词的赋值在原参数末尾追加同一框架中的平方、锚及最高秩界。 -/
noncomputable def il_frame_values_m {α : Type w} {n} (a : Fin n → α) (v : Fin 8 → α) : Fin (n+3) → α :=
  Fin.addCases a (fun i => [v 1,v 0,v 4].get i)

noncomputable def il_frame_slots_m {n} (want : List (Fin 22 × Fin n)) : List (Fin 22 × Fin (n+3)) :=
  want.map (fun q => (q.1,q.2.castAdd 3))

noncomputable def il_frame_test_m {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) : Formula 1 (n+3) :=
  il_archive_test_m (ω.castAdd 3) ((0 : Fin 3).natAdd n) ((2 : Fin 3).natAdd n) ((1 : Fin 3).natAdd n)
    (il_frame_slots_m want)

theorem il_frame_test_closed_l {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) :
    (il_frame_test_m ω want).FreeClosed :=
  il_archive_test_closed_l ..

private noncomputable def il_frame_coord_m {d} (i : Fin 8) : Term (d+8) :=
  .bound ⟨i.val,by omega⟩

/-- 量化统一秩预算和真实坍缩，只把原赋值留作自由参数。 -/
noncomputable def il_bad_ground_m {d n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d) : Formula 1 d :=
  let v := il_frame_coord_m (d := d)
  let b (i : Fin n) := rt_lift_m 8 (a i)
  rt_exists_m 8 <|
    .conj (il_aux_collapse_m (b ω) (v 4) (v 0) (v 1) (v 5) (v 6) (v 7)) <|
    .conj (il_archive_budget_m (v 0) (v 2) (v 3) (v 4)) <|
    .conj (nr_pair_tower_m (il_archive_key_depth_m+2) (b ω) (v 0)) <|
    .conj (rb_conj_m (fun i => .mem (b i) (v 0))) <|
      some_check_forces_m (il_frame_test_m ω want) (il_frame_values_m b v) (v 6) (v 7) (v 6)

set_option maxRecDepth 4096 in
theorem il_bad_ground_closed_l {d n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d)
    (closed : ∀ i, (a i).freeSupport = []) : (il_bad_ground_m ω want a).FreeClosed := by
  have lift i : (rt_lift_m 8 (a i)).freeSupport = [] := by simpa [rt_lift_m] using closed i
  apply (rt_exists_closed_l _).mpr
  -- 在抽象公式上组合闭性，避免检查合取时逐层计算配对塔。
  have join {p q : Formula 1 (d+8)} (hp : p.FreeClosed) (hq : q.FreeClosed) :
      (p.conj q).FreeClosed := ⟨hp, hq⟩
  refine join (il_aux_collapse_m_freeClosed _ _ _ _ _ _ _ (lift ω) rfl rfl rfl rfl rfl rfl) <|
    join (il_archive_budget_m_freeClosed _ _ _ _ rfl rfl rfl rfl) <|
    join (nr_pair_tower_closed_l _ _ _ (lift ω) rfl) (join ?_ ?_)
  · exact (rb_conj_closed_l _).mpr (fun i => ⟨lift i,rfl⟩)
  · apply some_check_forces_closed_l _ _ _ _ _ (il_frame_test_closed_l ω want) ?_ rfl rfl rfl
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [il_frame_values_m,Fin.addCases_left] using lift j
    · simp only [il_frame_values_m,Fin.addCases_right]
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) j

set_option maxRecDepth 4096 in
/-- 正文精确读作一份预算见证和一个强迫坏档案存在的非零条件。 -/
theorem il_bad_ground_sat_l (kp : M.Models KP) {d n} (ρ : Env M d)
    (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → Term d) :
    Formula.satisfies ρ (il_bad_ground_m ω want a) ↔ ∃ v : Fin 8 → M.Domain,
      Il_ground_frame_d ω (fun i => (a i).eval ρ) v ∧
      Some_check_forces_d (v 6) (v 7) (v 6) (il_frame_test_m ω want)
        (il_frame_values_m (fun i => (a i).eval ρ) v) := by
  rw [il_bad_ground_m,rt_exists_sat_l]
  apply exists_congr
  intro v
  have value (i : Fin 8) : (il_frame_coord_m i).eval (rt_push_d ρ 8 v) = v i :=
    rt_push_new_l ρ v i
  have all : (fun i => (il_frame_values_m (fun i => rt_lift_m 8 (a i))
        il_frame_coord_m i).eval (rt_push_d ρ 8 v)) =
      il_frame_values_m (fun i => (a i).eval ρ) v := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [il_frame_values_m,Fin.addCases_left,rt_lift_eval_l]
    · simp only [il_frame_values_m,Fin.addCases_right]
      exact Fin.cases (value 1) (Fin.cases (value 0) (Fin.cases (value 4) (fun j => Fin.elim0 j))) i
  have check := some_check_forces_sat_l kp.1 (rt_push_d ρ 8 v) (il_frame_test_m ω want)
    (il_frame_test_closed_l ω want)
    (il_frame_values_m (fun i => rt_lift_m 8 (a i)) il_frame_coord_m)
    (il_frame_coord_m 6) (il_frame_coord_m 7) (il_frame_coord_m 6)
  rw [all] at check
  change Formula.satisfies (rt_push_d ρ 8 v) _ ↔
    Some_check_forces_d (v 6) (v 7) (v 6) (il_frame_test_m ω want)
      (il_frame_values_m (fun i => (a i).eval ρ) v) at check
  simp only [Formula.satisfies_conj_iff,il_aux_collapse_sat_l kp.1,il_archive_budget_sat_l kp,
    nr_pair_tower_sat_l kp.1,rb_conj_sat_l,Formula.satisfies_mem_iff,rt_lift_eval_l,value,
    check,Il_ground_frame_d,and_assoc]

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AuxiliaryGroundFrame

section _merged_1_AuxiliaryArchive
/-! # 实际辅助泛型扩张之间的完整坏历史比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive Internal Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M N : Structure.{u}}

/-- 固定槽位的原参数通过实际泛型编号选取。完整档案的双向转移使用
    同一次辅助强迫、同一公共秩域及同一旧词空间。 -/
theorem il_aux_archive_l (kp : M.Models KP) (kn : N.Models KP)
    (sep : Sep_schema_d M) (sepN : Sep_schema_d N)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (powerN : ∀ A, ∃ P, N.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {ω θ A X B R : M.Domain} {U V : Nat → M.Domain} (hw : M.IsOmega ω)
    (oθ : M.IsOrdinal θ) (trA : M.TransitiveSet A)
    (θX : M.MemberSubset θ X) (aX : M.MemberSubset A X) (inh : ∃ x, M.mem x X)
    (grid : Nr_grid_d ω U V) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (U n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (U n) → KPair_d M r t p → M.mem r A)
    (space : Fseq_space_d (kp_pair_l kp) ω X B) (O : Cond_order_d M B R B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {G : N.Domain → Prop} (g : Generic_d N (j B) (j R) (j B) G) :
    let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
    let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
    ∃ (e : M.Domain → E.Domain) (k : E.Domain → F.Domain)
        (pairE : ∀ x y, ∃ p, Pair_d E p x y) (pairF : ∀ x y, ∃ p, Pair_d F p x y)
        (I J h D S c : F.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧ (∀ a, (k (e a)).val = ground_map_l N wn (j a)) ∧
      F.IsOmega (k (e ω)) ∧ F.MemberSubset I (k (e ω)) ∧ Wc_iso_d I J (k (e θ)) h ∧
      F.MemberSubset D (k (e ω)) ∧ Wc_iso_d D S (k (e A)) c ∧
      ∀ want : List (Fin 22 × {a : M.Domain // M.mem a A}),
        Il_param_archive_d (kpair_interpretation_l E (ext_extensional_l _ _) pairE)
            (e ω) (e (U 1)) (e θ) (e A) (want.map (fun q => (q.1,e q.2.val))) ↔
          Il_param_archive_d (kpair_interpretation_l F (ext_extensional_l _ _) pairF)
            (k (e ω)) (k (e (U 1))) (k (e θ)) (k (e A)) (want.map (fun q => (q.1,k (e q.2.val)))) := by
  let W := il_weak_names_l kp wf B
  let Z := il_weak_names_l kn wn (j B)
  let E := ext_structure_l W (G ∘ j)
  let F := ext_structure_l Z G
  have extE := ext_extensional_l W (G ∘ j)
  have extF := ext_extensional_l Z G
  have empty {T : Structure.{u}} (ht : T.Models KP) (P : T.Domain) : ∃ t, Name_d T P t := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty ht
    exact ⟨z,name_empty_l T (KP.exists_pair ht) P z hz⟩
  have small := g.ground_pull_l kp kn.1 j ji jf
  have on := image_cond_order_l kp kn.1 j ji jf O
  have pairE := val_pair_l kp wf (ground_setlike_l M) (empty kp B) small
  have pairF := val_pair_l kn wn (ground_setlike_l N) (empty kn (j B)) g
  have sepE : Sep0_schema_d E :=
    Sep_schema_d.bounded_l (val_separation_l kp sep wf (ground_setlike_l M) (empty kp B) O small)
  have sepF : Sep0_schema_d F :=
    Sep_schema_d.bounded_l (val_separation_l kn sepN wn (ground_setlike_l N) (empty kn (j B)) on g)
  obtain_dep ⟨e,k,L,I,J,h,D,S,c,emap,ef,ki,kf,_,kmap,hwE,hwF,_,iw,rank,dw,ref,iwF,rankF,dwF,refF,words,wordsF,branches⟩ :=
    il_aux_shared_l kp kn sep power wf wn j ji jf hw oθ trA θX aX inh space O order g
  have ei : Function.Injective e := fun a b eq => ground_map_injective_l M wf kp.1
    ((emap a).symm.trans ((congrArg (fun x : E.Domain => x.val) eq).trans (emap b)))
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have sub {a b} (h : M.MemberSubset a b) : E.MemberSubset (e a) (e b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (ef a x).mp hx
    exact mem.mpr (h y hy)
  have ordE := image_ordinal_l e ei ef kp.1 (ext_foundation_l W (G ∘ j)) (hw.isOrdinal kp)
  have ordF := image_ordinal_l k ki kf extE (ext_foundation_l Z G) ordE
  have ωA : M.MemberSubset ω A := grid.start ▸ rows 0 (Nat.zero_le d)
  obtain_dep ⟨z,emptyZ,zw⟩ := hw.1.1
  obtain_dep ⟨one,zOne,ow⟩ := hw.1.2 z zw
  have zo : e z ≠ e one := ei.ne (fun h => emptyZ z (h.symm ▸ zOne.predecessor_mem))
  obtain_dep ⟨P,prodA⟩ := KP.kprod_exists_l kp A ω
  obtain ⟨Q,prodω⟩ := KP.kprod_exists_l kp ω ω
  have keysE n (nd : n ≤ d) t p r (tw : E.mem t (e ω)) (hp : E.mem p (e (U n)))
      (cr : KPair_d E r t p) : E.mem r (e A) := by
    obtain ⟨a,aw,rfl⟩ := (ef ω t).mp tw
    obtain ⟨b,bU,rfl⟩ := (ef (U n) p).mp hp
    obtain_dep ⟨q,cq⟩ := (kp_pair_l kp).total a b
    exact (kpair_unique_l E extE (image_kpair_l e ef cq) cr) ▸ mem.mpr (keys n nd a b q aw bU cq)
  have coordinates {T : Structure.{u+1}} {C L A f : T.Domain} (ref : Wc_iso_d C L A f) :
      ∃ code : {a : T.Domain // T.mem a A} → {i : T.Domain // T.mem i C},
        ∀ a, Rd_entry_d (code a).val a.val f := by
    refine Classical.axiomOfChoice (r := fun (a : {a : T.Domain // T.mem a A})
      (i : {i : T.Domain // T.mem i C}) => Rd_entry_d i.val a.val f) ?_
    intro a
    obtain_dep ⟨i,hi,ic⟩ := ref.onto a.val a.property
    exact ⟨⟨i,hi⟩,ic⟩
  obtain_dep ⟨code,read⟩ := coordinates ref
  obtain_dep ⟨codeF,readF⟩ := coordinates refF
  refine_pack ⟨e,k,pairE,pairF,k I,k J,k h,k D,k S,k c,emap,kmap,hwF,iwF,rankF,dwF,refF,?_⟩
  intro want
  let put (a : {x : M.Domain // M.mem x A}) : {x : E.Domain // E.mem x (e A)} := ⟨e a.val,mem.mpr a.property⟩
  let putF (a : {x : E.Domain // E.mem x (e A)}) : {x : F.Domain // F.mem x (k (e A))} :=
    ⟨k a.val,(kf _ _).mpr ⟨a.val,a.property,rfl⟩⟩
  let wantE := want.map (fun q => (q.1,put q.2))
  let wantF := wantE.map (fun q => (q.1,putF q.2))
  let fixed := wantE.map (fun q => (q.1,code q.2))
  have eq : wantF.map (fun q => (q.1,codeF q.2)) = fixed.map (il_fixed_image_m k kf) := by
    simp only [wantF,fixed,List.map_map]
    apply List.map_congr_left
    intro q _
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    have before := read q.2
    have after := (image_entry_iff_l k ki kf pairE extF _ _ _).mp before
    exact refF.injective _ (codeF (putF q.2)).property _ ((kf _ _).mpr ⟨_,(code q.2).property,rfl⟩)
      _ (putF q.2).property (readF (putF q.2)) after
  have gridE := grid.image_l kp.1 extE (KP.exists_pair kp) pairE e ei ef
  have gridF := gridE.image_l extE extF pairE pairF k ki kf
  have compare := il_bad_archive_absolute_l (J := J) extE extF sepE sepF pairE pairF k ki kf hwE ordE hwF ordF
    (mem.mpr zw) (mem.mpr ow) zo words wordsF dw ref refF (sub ωA) iw
    (image_product_l (hEM := kp.1) (hPM := KP.exists_pair kp) (hEN := extE) (hPN := pairE) e ei ef prodA)
    (image_product_l (hEM := kp.1) (hPM := KP.exists_pair kp) (hEN := extE) (hPN := pairE) e ei ef prodω)
    gridE depth (fun n nd => sub (rows n nd)) keysE fixed (branches enum sepN powerN)
  let KE := kpair_interpretation_l E extE pairE
  let KF := kpair_interpretation_l F extF pairF
  have left := il_param_archive_l extE sepE KE.total KE gridE.square_l iw dw rank ref wantE code read
  have right := il_param_archive_l extF sepF KF.total KF gridF.square_l iwF dwF rankF refF wantF codeF readF
  rw [eq] at right
  simpa only [wantE,wantF,put,putF,KE,KF,List.map_map,Function.comp_def] using!
    left.trans (compare.trans right.symm)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AuxiliaryArchive

section _merged_2_AuxiliaryArchiveGround
/-! # 实际辅助泛型中读取地面档案见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M N : Structure.{u}}

/-- 在同一个外层泛型内比较地面见证与完整档案。
    正向只要求该泛型接受见证的公共加强，反向在该滤子内找回地面条件。 -/
theorem il_aux_ground_archive_l (kp : M.Models KP) (kn : N.Models KP)
    (sep : Sep_schema_d M) (sepN : Sep_schema_d N)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (powerN : ∀ A, ∃ P, N.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {n} (ω P θ A : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → M.Domain)
    (ha : ∀ q ∈ want, M.mem (a q.2) (a A))
    {X B R : M.Domain} {U V : Nat → M.Domain}
    (hw : M.IsOmega (a ω)) (oθ : M.IsOrdinal (a θ)) (trA : M.TransitiveSet (a A))
    (θX : M.MemberSubset (a θ) X) (aX : M.MemberSubset (a A) X) (inh : ∃ x, M.mem x X)
    (grid : Nr_grid_d (a ω) U V) (pU : a P = U 1) {d : Nat} (depth : 23 + il_bad_query_m.height_l ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (U n) (a A))
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t (a ω) → M.mem p (U n) → KPair_d M r t p → M.mem r (a A))
    (space : Fseq_space_d (kp_pair_l kp) (a ω) X B) (O : Cond_order_d M B R B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {G : N.Domain → Prop} (g : Generic_d N (j B) (j R) (j B) G) :
    let W := il_weak_names_l kn wn (j B)
    let F := ext_structure_l W G
    ∃ (f : M.Domain → F.Domain) (pair : ∀ x y, ∃ p, Pair_d F p x y) (I J h D S c : F.Domain),
      (∀ x, (f x).val = ground_map_l N wn (j x)) ∧
      F.IsOmega (f (a ω)) ∧ F.MemberSubset I (f (a ω)) ∧ Wc_iso_d I J (f (a θ)) h ∧
      F.MemberSubset D (f (a ω)) ∧ Wc_iso_d D S (f (a A)) c ∧
      ((∃ q, G (j q) ∧ Check_forces_at_d B R B q (il_archive_test_m ω P θ A want) a) ↔
        Il_param_archive_d (kpair_interpretation_l F (ext_extensional_l W G) pair)
          (f (a ω)) (f (a P)) (f (a θ)) (f (a A)) (want.map (fun q => (q.1,f (a q.2))))) := by
  obtain_dep ⟨e,k,pairE,pairF,I,J,h,D,S,c,emap,kmap,ωF,iw,rank,dw,ref,compare⟩ :=
    il_aux_archive_l kp kn sep sepN power powerN enum wf wn j ji jf
    hw oθ trA θX aX inh grid depth rows keys space O order g
  let wanted : List (Fin 22 × {x : M.Domain // M.mem x (a A)}) :=
    want.attach.map (fun q => (q.val.1,⟨a q.val.2,ha q.val q.property⟩))
  have empty : ∃ t, Name_d M B t := by
    obtain_dep ⟨s,hs⟩ := KP.exists_empty kp
    exact ⟨s,name_empty_l M (KP.exists_pair kp) B s hs⟩
  have small := g.ground_pull_l kp kn.1 j ji jf
  have check := il_ground_archive_generic_l kp sep wf O empty ω P θ A want a hw small e emap
  have agreement := compare wanted
  have projection {T : Type (u+1)} (m : M.Domain → T) :
      wanted.map (fun q => (q.1,m q.2.val)) = want.map (fun q => (q.1,m (a q.2))) := by
    simp only [wanted,List.map_map,Function.comp_def]
    exact List.attach_map_val (l := want) (f := fun q => (q.1,m (a q.2)))
  rw [projection e,projection (fun x => k (e x)),← pU] at agreement
  exact_pack ⟨k ∘ e,pairF,I,J,h,D,S,c,kmap,ωF,iw,rank,dw,ref,check.trans agreement⟩

/-- 每一份通过地面公式的框架都在同一个真实外层扩张中给出三层秩、
    两份实际数字副本及地面强迫与实际坏历史档案之间的双向比较。 -/
theorem il_aux_ground_budget_l (kp : M.Models KP) (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : _root_.WellFounded M.mem) (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {n} (ω : Fin n) (want : List (Fin 22 × Fin n)) (a : Fin n → M.Domain) (hw : M.IsOmega (a ω))
    (s : Fin 8 → M.Domain) (frame : Il_ground_frame_d ω a s) :
    let A := s 0
    let P := s 1
    let ν := s 2
    let μ := s 3
    let θ := s 4
    let B := s 6
    let R := s 7
    ∀ {G : N.Domain → Prop}, Generic_d N (j B) (j R) (j B) G →
      let kn := ZF.modelsKP (ZFC.models_zf_l zc)
      let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
      ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC) (V U W E S e D T k : F.Domain),
        let kf := ZF.modelsKP (ZFC.models_zf_l zfc)
        let I := kp_pair_l kf
        let good := ∃ q, G (j q) ∧ Check_forces_at_d B R B q (il_frame_test_m ω want) (il_frame_values_m a s)
        (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
        (∀ x y, F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y) ∧
        F.IsOmega (f (a ω)) ∧ F.IsCartesianProduct I (f P) (f (a ω)) (f (a ω)) ∧
        F.IsLimitOrdinal (f ν) ∧ V_d I (f ν) V ∧ F.mem (f A) V ∧ (∀ i, F.mem (f (a i)) V) ∧
        F.mem (f ν) (f μ) ∧ F.IsLimitOrdinal (f μ) ∧ V_d I (f μ) U ∧
        F.mem (f μ) (f θ) ∧ F.IsLimitOrdinal (f θ) ∧ V_d I (f θ) W ∧ F.MemberSubset (f A) W ∧
        F.MemberSubset E (f (a ω)) ∧ Wc_iso_d E S (f θ) e ∧
        F.MemberSubset D (f (a ω)) ∧ Wc_iso_d D T (f A) k ∧
        (good ↔ Il_param_archive_d I (f (a ω)) (f P) (f θ) (f A) (want.map (fun q => (q.1,f (a q.2))))) ∧
        (good → ∃ (C p : F.Domain) (b : Fin 22 → F.Domain),
          F.TransitiveSet C ∧ F.MemberSubset (f A) C ∧ F.mem p C ∧ (∀ i, F.mem (b i) C) ∧
          Rt_tuple_d b p ∧ Il_bad_cols_d kf b ∧ ∀ q ∈ want, b q.1 = f (a q.2)) := by
  dsimp only
  intro G g
  let A := s 0
  let P := s 1
  let θ := s 4
  let X := s 5
  let B := s 6
  let R := s 7
  let Z := ZFC.models_zf_l zc
  let kn := ZF.modelsKP Z
  obtain_dep ⟨collapse,budget,tower,aA⟩ := frame
  obtain_dep ⟨space,O,order⟩ := il_aux_collapse_order_l kp collapse
  obtain_dep ⟨U,V,grid⟩ := nr_grid_exists_l kp (a ω)
  obtain_dep ⟨_,bounds⟩ := grid.key_bound_l tower
  have pEq : U 1 = P := kp.1.eq_of_same_members _ _
    (fun p => (grid.square_l p).trans (collapse.2.1 p).symm)
  have tx x (hx : M.mem x θ) := (collapse.2.2.1 x).mpr (.inl hx)
  have ax x (hx : M.mem x A) := (collapse.2.2.1 x).mpr (.inr hx)
  have nonempty : ∃ x, M.mem x X := ⟨a ω,ax (a ω) (aA ω)⟩
  let v := il_frame_values_m a s
  let w := il_frame_slots_m want
  have vω : v (ω.castAdd 3) = a ω := Fin.addCases_left ω
  have vP' : v ((0 : Fin 3).natAdd n) = P := Fin.addCases_right 0
  have vP : v ((0 : Fin 3).natAdd n) = U 1 := vP'.trans pEq.symm
  have vA : v ((1 : Fin 3).natAdd n) = A := Fin.addCases_right 1
  have vθ : v ((2 : Fin 3).natAdd n) = θ := Fin.addCases_right 2
  have typed : ∀ q ∈ w, M.mem (v q.2) (v ((1 : Fin 3).natAdd n)) := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    rw [vA,show v (p.2.castAdd 3) = a p.2 from Fin.addCases_left p.2]
    exact aA p.2
  have h := il_aux_ground_archive_l kp kn sep (ZF.separates_l Z) power (ZF.exists_powerSet Z) enum wf wn j ji jf
    (ω.castAdd 3) ((0 : Fin 3).natAdd n) ((2 : Fin 3).natAdd n) ((1 : Fin 3).natAdd n) w v typed
    (vω.symm ▸ hw) (vθ.symm ▸ budget.2.2.2.2.2.1) (vA.symm ▸ collapse.1)
    (vθ.symm ▸ tx) (vA.symm ▸ ax) nonempty
    (vω.symm ▸ grid) vP il_archive_key_depth_l (fun m hm => vA.symm ▸ (bounds m hm).1)
    (fun m hm t p r ht hp c => vA.symm ▸ (bounds m hm).2.2 t p r (vω ▸ ht) (.inl hp) c)
    (vω.symm ▸ space) O order g
  obtain_dep ⟨f,pair,E,S,e,D,T,k,fmap,hwF,ew,copy,dw,ref,eq⟩ := h
  have empty : ∃ s, Name_d N (j B) s := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kn
    exact ⟨z,name_empty_l N (KP.exists_pair kn) (j B) z hz⟩
  have zfc := val_extension_zfc_l (image_cond_order_l kp kn.1 j ji jf O) zc wn empty g
  let ZF' := ZFC.models_zf_l zfc
  let K := ZF.modelsKP ZF'
  let I := kp_pair_l K
  let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
  have fi : Function.Injective f := fun x y xy => ji (ground_map_injective_l N wn kn.1
    ((fmap x).symm.trans ((congrArg (fun t : F.Domain => t.val) xy).trans (fmap y))))
  have full x (y : F.Domain) : F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y := by
    change y.val ∈ (f x).val ↔ _
    rw [fmap]
    constructor
    · intro hy
      obtain_dep ⟨s,sx,sy⟩ := (ground_map_full_l N wn (j x) y.val).mp hy
      obtain ⟨t,tx,rfl⟩ := (jf x s).mp sx
      exact ⟨t,tx,Subtype.ext ((fmap t).trans sy)⟩
    · rintro ⟨t,tx,rfl⟩
      exact (ground_map_full_l N wn (j x) (f t).val).mpr
        ⟨j t,(jf x (j t)).mpr ⟨t,tx,rfl⟩,(fmap t).symm⟩
  obtain_dep ⟨V,U',W,lim,rV,aV,lt,lim',rU,lt',lim'',rW,aW⟩ :=
    il_archive_budget_image_l kp ZF' wf f fi full budget
  have all i : F.mem (f (a i)) V :=
    v_transitive_l I rV (f A) aV (f (a i)) ((image_member_l f fi full).mpr (aA i))
  have prod : F.IsCartesianProduct I (f P) (f (a ω)) (f (a ω)) :=
    image_product_l (hEM := kp.1) (hPM := KP.exists_pair kp) (hEN := K.1) (hPN := KP.exists_pair K) f fi full collapse.2.1
  have copy' : Wc_iso_d E S (f θ) e := by simpa only [vθ] using copy
  have ref' : Wc_iso_d D T (f A) k := by simpa only [vA] using ref
  refine_pack ⟨f,zfc,V,U',W,E,S,e,D,T,k,fmap,fi,full,vω ▸ hwF,prod,lim,rV,aV,all,lt,lim',rU,lt',lim'',rW,aW,
    vω ▸ ew,copy',vω ▸ dw,ref',?_,?_⟩
  · simpa only [vω,vθ,vP',vA,il_frame_test_m,w,il_frame_slots_m,List.map_map,Function.comp_def,v,
      il_frame_values_m,Fin.addCases_left,I,kp_pair_l] using! eq
  · intro good
    have archive : Il_param_archive_d I (f (a ω)) (f P) (f θ) (f A) (want.map (fun q => (q.1,f (a q.2)))) := by
      simpa only [vω,vθ,vP',vA,w,il_frame_slots_m,List.map_map,Function.comp_def,v,il_frame_values_m,
        Fin.addCases_left,I,kp_pair_l] using! eq.mp good
    obtain_dep ⟨C,p,b,tr,inc,pc,bc,tuple,hist,read⟩ := il_param_archive_collapse_l K (ZF.separates_l ZF') archive
    exact_pack ⟨C,p,b,tr,inc,pc,bc,tuple,hist,fun q hq => read _ (List.mem_map.mpr ⟨q,hq,rfl⟩)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_AuxiliaryArchiveGround
