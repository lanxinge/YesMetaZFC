import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryShared
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveImage
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveReindex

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
    obtain ⟨z,hz⟩ := KP.exists_empty ht
    exact ⟨z,name_empty_l T (KP.exists_pair ht) P z hz⟩
  have small := g.ground_pull_l kp kn.1 j ji jf
  have on := image_cond_order_l kp kn.1 j ji jf O
  have pairE := val_pair_l kp wf (ground_setlike_l M) (empty kp B) small
  have pairF := val_pair_l kn wn (ground_setlike_l N) (empty kn (j B)) g
  have sepE : Sep0_schema_d E :=
    Sep_schema_d.bounded_l (val_separation_l kp sep wf (ground_setlike_l M) (empty kp B) O small)
  have sepF : Sep0_schema_d F :=
    Sep_schema_d.bounded_l (val_separation_l kn sepN wn (ground_setlike_l N) (empty kn (j B)) on g)
  obtain ⟨e,k,L,I,J,h,D,S,c,emap,ef,ki,kf,_,kmap,hwE,hwF,_,iw,rank,dw,ref,iwF,rankF,dwF,refF,words,wordsF,branches⟩ :=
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
  obtain ⟨z,emptyZ,zw⟩ := hw.1.1
  obtain ⟨one,zOne,ow⟩ := hw.1.2 z zw
  have zo : e z ≠ e one := ei.ne (fun h => emptyZ z (h.symm ▸ zOne.predecessor_mem))
  obtain ⟨P,prodA⟩ := KP.kprod_exists_l kp A ω
  obtain ⟨Q,prodω⟩ := KP.kprod_exists_l kp ω ω
  have keysE n (nd : n ≤ d) t p r (tw : E.mem t (e ω)) (hp : E.mem p (e (U n)))
      (cr : KPair_d E r t p) : E.mem r (e A) := by
    obtain ⟨a,aw,rfl⟩ := (ef ω t).mp tw
    obtain ⟨b,bU,rfl⟩ := (ef (U n) p).mp hp
    obtain ⟨q,cq⟩ := (kp_pair_l kp).total a b
    exact (kpair_unique_l E extE (image_kpair_l e ef cq) cr) ▸ mem.mpr (keys n nd a b q aw bU cq)
  have coordinates {T : Structure.{u+1}} {C L A f : T.Domain} (ref : Wc_iso_d C L A f) :
      ∃ code : {a : T.Domain // T.mem a A} → {i : T.Domain // T.mem i C},
        ∀ a, Rd_entry_d (code a).val a.val f := by
    refine Classical.axiomOfChoice (r := fun (a : {a : T.Domain // T.mem a A})
      (i : {i : T.Domain // T.mem i C}) => Rd_entry_d i.val a.val f) ?_
    intro a
    obtain ⟨i,hi,ic⟩ := ref.onto a.val a.property
    exact ⟨⟨i,hi⟩,ic⟩
  obtain ⟨code,read⟩ := coordinates ref
  obtain ⟨codeF,readF⟩ := coordinates refF
  refine ⟨e,k,pairE,pairF,k I,k J,k h,k D,k S,k c,emap,kmap,hwF,iwF,rankF,dwF,refF,?_⟩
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
