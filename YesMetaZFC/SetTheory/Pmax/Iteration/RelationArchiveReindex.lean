import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveProgram

/-! # 在旧数字平方上更换档案的两个固定副本 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private theorem il_graph_separate_l (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {D E P : M.Domain} {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    {r : M.Domain → M.Domain → Prop}
    (read : ∀ p, φ.toUnarySchema.denote ρ p ↔
      ∃ x, M.mem x D ∧ ∃ y, M.mem y E ∧ KPair_d M p x y ∧ r x y)
    (bound : ∀ x y p, M.mem x D → M.mem y E → KPair_d M p x y → M.mem p P)
    (total : ∀ x, M.mem x D → ∃ y, M.mem y E ∧ r x y)
    (unique : ∀ x y v, M.mem x D → M.mem y E → M.mem v E → r x y → r x v → y = v) :
    ∃ G, Fn0_d D E G ∧ ∀ x y, Rd_entry_d x y G ↔ M.mem x D ∧ M.mem y E ∧ r x y := by
  obtain_dep ⟨G,hG⟩ := sep φ ρ P
  have row p : M.mem p G ↔ ∃ x, M.mem x D ∧ ∃ y, M.mem y E ∧ KPair_d M p x y ∧ r x y := by
    refine (hG p).trans ((and_congr_right fun _ => read p).trans ?_)
    exact ⟨And.right,fun h => ⟨h.elim fun x ⟨hx,y,hy,c,_⟩ => bound x y p hx hy c,h⟩⟩
  have entries x y : Rd_entry_d x y G ↔ M.mem x D ∧ M.mem y E ∧ r x y := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨a,ha,b,hb,h,ab⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c h
      exact ⟨ha,hb,ab⟩
    · rintro ⟨hx,hy,h⟩
      obtain_dep ⟨p,c⟩ := pair x y
      exact ⟨p,c,(row p).mpr ⟨x,hx,y,hy,c,h⟩⟩
  refine ⟨G,⟨?_,?_,?_⟩,entries⟩
  · intro p hp
    obtain_dep ⟨x,hx,y,hy,c,_⟩ := (row p).mp hp
    exact ⟨x,hx,y,hy,c⟩
  · intro x hx
    obtain_dep ⟨y,hy,h⟩ := total x hx
    exact ⟨y,hy,(entries x y).mpr ⟨hx,hy,h⟩⟩
  · exact fun x hx y hy v hv xy xv => unique x y v hx hy hv ((entries x y).mp xy).2.2 ((entries x v).mp xv).2.2

private set_predicate Il_rank_reindex_row_d / il_rank_reindex_row_m (D E I T F h k p) in M :=
  ⟪∃ x ∈ D, ∃ j ∈ E, kpair0_sat_l(p,x,j) ∧ ∃ i ∈ I, ∃ a ∈ T,
    rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(j,a,k)⟫

/-- 原秩值代表的序数保持原值，只在新的序数副本中更换其编号。 -/
theorem il_rank_reindex_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω P D R I J E S T F h k : M.Domain}
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (dw : M.MemberSubset D ω) (ew : M.MemberSubset E ω)
    (old : Wc_iso_d I J T h) (new : Wc_iso_d E S T k) (rank : Il_rank_num_d D R I J F) :
    ∃ G, Il_rank_num_d D R E S G := by
  let ρ : Env M 7 := ⟨fun i => [D,E,I,T,F,h,k].get i,fun _ => P⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ il_rank_reindex_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))) }
  let r x j := ∃ i, M.mem i I ∧ ∃ a, M.mem a T ∧ Rd_entry_d x i F ∧ Rd_entry_d i a h ∧ Rd_entry_d j a k
  have ht x (hx : M.mem x D) : ∃ j, M.mem j E ∧ r x j := by
    obtain_dep ⟨i,hi,xi⟩ := rank.1.2.1 x hx
    obtain_dep ⟨a,ha,ia⟩ := old.function.2.1 i hi
    obtain_dep ⟨j,hj,ja⟩ := new.onto a ha
    exact_pack ⟨j,hj,i,hi,a,ha,xi,ia,ja⟩
  have hu x j l (hx : M.mem x D) (hj : M.mem j E) (hl : M.mem l E) :
      r x j → r x l → j = l := by
    rintro ⟨i,hi,a,ha,xi,ia,ja⟩ ⟨m,hm,b,hb,xm,mb,lb⟩
    have im := rank.1.2.2 x hx i hi m hm xi xm
    have ab := old.function.2.2 i hi a ha b hb ia (im.symm ▸ mb)
    exact new.injective j hj l hl a ha ja (ab.symm ▸ lb)
  obtain_dep ⟨G,hG,read⟩ := il_graph_separate_l (r := r) (D := D) (E := E) sep pair φ ρ
    (fun p => readₛ il_rank_reindex_row_sat_l ext (ρ.push p)
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest)
    (fun x j p hx hj c => (square p).mpr ⟨x,dw x hx,j,ew j hj,c⟩) ht hu
  refine ⟨G,hG,fun x hx y hy j hj l hl xy xj yl => ?_⟩
  obtain_dep ⟨i,hi,a,ha,xi,ia,ja⟩ := ((read x j).mp xj).2.2
  obtain_dep ⟨m,hm,b,hb,ym,mb,lb⟩ := ((read y l).mp yl).2.2
  exact (new.member j hj l hl a ha b hb ja lb).mpr
    ((old.member i hi m hm a ha b hb ia mb).mp (rank.2 x hx y hy i hi m hm xy xi ym))

private set_predicate Il_anchor_reindex_row_d / il_anchor_reindex_row_m (D E I T F h k p) in M :=
  ⟪∃ j ∈ E, ∃ x ∈ D, kpair0_sat_l(p,j,x) ∧ ∃ i ∈ I, ∃ a ∈ T,
    rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(j,a,k)⟫

/-- 新参数编号先对回同一个参数值，再读取旧匹配图。恢复的图逐点保留参数值。 -/
theorem il_anchor_reindex_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω P D R I J E S T F h k : M.Domain}
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (dw : M.MemberSubset D ω) (ew : M.MemberSubset E ω)
    (old : Wc_iso_d I J T h) (new : Wc_iso_d E S T k) (anchor : Il_anchor0_d I J D R F) :
    ∃ G, Il_anchor0_d E S D R G ∧ ∀ i j a x, Rd_entry_d i a h → Rd_entry_d j a k →
      (Rd_entry_d j x G ↔ Rd_entry_d i x F) := by
  let ρ : Env M 7 := ⟨fun i => [D,E,I,T,F,h,k].get i,fun _ => P⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ il_anchor_reindex_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))) }
  let r j x := ∃ i, M.mem i I ∧ ∃ a, M.mem a T ∧ Rd_entry_d i x F ∧ Rd_entry_d i a h ∧ Rd_entry_d j a k
  have ht j (hj : M.mem j E) : ∃ x, M.mem x D ∧ r j x := by
    obtain_dep ⟨a,ha,ja⟩ := new.function.2.1 j hj
    obtain_dep ⟨i,hi,ia⟩ := old.onto a ha
    obtain_dep ⟨x,hx,ix⟩ := anchor.1.2.1 i hi
    exact_pack ⟨x,hx,i,hi,a,ha,ix,ia,ja⟩
  have hu j x y (hj : M.mem j E) (hx : M.mem x D) (hy : M.mem y D) :
      r j x → r j y → x = y := by
    rintro ⟨i,hi,a,ha,ix,ia,ja⟩ ⟨l,hl,b,hb,ly,lb,jb⟩
    have ab := new.function.2.2 j hj a ha b hb ja jb
    have il := old.injective i hi l hl a ha ia (ab.symm ▸ lb)
    exact anchor.1.2.2 i hi x hx y hy ix (il.symm ▸ ly)
  obtain_dep ⟨G,hG,read⟩ := il_graph_separate_l (r := r) (D := E) (E := D) sep pair φ ρ
    (fun p => readₛ il_anchor_reindex_row_sat_l ext (ρ.push p)
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest)
    (fun j x p hj hx c => (square p).mpr ⟨j,ew j hj,x,dw x hx,c⟩) ht hu
  have value i j a x (ia : Rd_entry_d i a h) (ja : Rd_entry_d j a k) :
      Rd_entry_d j x G ↔ Rd_entry_d i x F := by
    constructor
    · intro jx
      obtain_dep ⟨l,hl,b,hb,lx,lb,jb⟩ := ((read j x).mp jx).2.2
      have ab := new.function.2.2 j (new.function.bound_l ja).1 a (new.function.bound_l ja).2 b hb ja jb
      exact (old.injective i (old.function.bound_l ia).1 l hl a (old.function.bound_l ia).2 ia (ab.symm ▸ lb)).symm ▸ lx
    · intro ix
      exact (read j x).mpr ⟨(new.function.bound_l ja).1,(anchor.1.bound_l ix).2,
        i,(old.function.bound_l ia).1,a,(old.function.bound_l ia).2,ix,ia,ja⟩
  refine ⟨G,⟨hG,?_⟩,value⟩
  intro j hj x hx jx y hy
  obtain_dep ⟨i,hi,a,ha,ix,ia,ja⟩ := ((read j x).mp jx).2.2
  constructor
  · intro yx
    obtain_dep ⟨l,hl,li,ly⟩ := (anchor.2 i hi x hx ix y hy).mp yx
    obtain_dep ⟨b,hb,lb⟩ := old.function.2.1 l hl
    obtain_dep ⟨m,hm,mb⟩ := new.onto b hb
    exact ⟨m,hm,(new.member m hm j hj b hb a ha mb ja).mpr
      ((old.member l hl i hi b hb a ha lb ia).mp li),(value l m b y lb mb).mpr ly⟩
  · rintro ⟨m,hm,mj,my⟩
    obtain_dep ⟨l,hl,b,hb,ly,lb,mb⟩ := ((read m y).mp my).2.2
    exact (anchor.2 i hi x hx ix y hy).mpr ⟨l,hl,
      (old.member l hl i hi b hb a ha lb ia).mpr ((new.member m hm j hj b hb a ha mb ja).mp mj),ly⟩

noncomputable def Il_param_archive_d (K : kpair_convention_l.Interpretation M) (ω P θ A : M.Domain)
    (want : List (Fin 22 × M.Domain)) : Prop :=
  ∃ I J h E S k, M.MemberSubset I ω ∧ M.MemberSubset E ω ∧ Wc_iso_d I J θ h ∧ Wc_iso_d E S A k ∧
    Il_archive_record_d K ω P I J E S (fun v H => ∀ q ∈ want,
      ∃ i, M.mem i E ∧ Rd_entry_d i q.2 k ∧ Rd_entry_d i (v q.1) H)

/-- 档案的存在性只依赖真实参数值和秩域。给定任意实际副本，
    在同一数字平方上更换秩及匹配两列，候选边图和根行保持原值。 -/
theorem il_param_archive_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    (K : kpair_convention_l.Interpretation M)
    {ω P θ A I J E S h k : M.Domain}
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (iw : M.MemberSubset I ω) (ew : M.MemberSubset E ω)
    (rank : Wc_iso_d I J θ h) (ref : Wc_iso_d E S A k)
    (want : List (Fin 22 × {a : M.Domain // M.mem a A}))
    (code : {a : M.Domain // M.mem a A} → {j : M.Domain // M.mem j E})
    (read : ∀ a, Rd_entry_d (code a).val a.val k) :
    Il_param_archive_d K ω P θ A (want.map (fun q => (q.1,q.2.val))) ↔
      Il_bad_archive_d K ω P I J E S (want.map (fun q => (q.1,code q.2))) := by
  constructor
  · rintro ⟨I₀,J₀,h₀,E₀,S₀,k₀,_,_,rank₀,ref₀,D,R,e,dw,rp,typed,bad,he,⟨F,hF⟩,H,hH,fixed⟩
    obtain_dep ⟨G,hG⟩ := il_rank_reindex_l ext sep pair square dw iw rank₀ rank hF
    obtain_dep ⟨U,hU,codeRead⟩ := il_anchor_reindex_l ext sep pair square dw ew ref₀ ref hH
    refine_pack ⟨D,R,e,dw,rp,typed,bad,he,⟨G,hG⟩,U,hU,?_⟩
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain_dep ⟨i,_,ia,ix⟩ := fixed (p.1,p.2.val) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact (codeRead i (code p.2).val p.2.val _ ia (read p.2)).mpr ix
  · rintro ⟨D,R,e,dw,rp,typed,bad,he,rank',H,hH,fixed⟩
    refine_pack ⟨I,J,h,E,S,k,iw,ew,rank,ref,D,R,e,dw,rp,typed,bad,he,rank',H,hH,?_⟩
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨(code p.2).val,(code p.2).property,read p.2,fixed _ (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

end YesMetaZFC.SetTheory.Pmax
