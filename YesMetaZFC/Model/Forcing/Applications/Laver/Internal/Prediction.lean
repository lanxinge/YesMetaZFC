import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Stems

/-! # 任意内部理想 Laver 泛型枝的下一位

旧表 A 可以根据此前全部有限历史 t 改变猜测。每一行只要能被理想中的集合
覆盖，就能从任意条件同干剪枝，使以后每一步都走出该行。所有历史、表、树
和稠密要求都是地模型的对象，长度不要求在外部标准。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset
variable (I : kpair_convention_l.Interpretation M)

/-- t 是历史，k 是候选下一位。每行只要求在 ω 上由某个小集覆盖。 -/
defₛ SmallRows_l (ω J F A : M.Domain) : Prop :=
  ∀ t, M.mem t F → ∃ D, M.mem D J ∧ ∀ k, M.mem k ω → M.PairMember I t k A → M.mem k D

/-- 从 s 到 v 的每条边都避开 A 对其起点给出的猜测。 -/
set_predicate Lp_pass_d / lp_pass_m (ω F A s v) in M using I :=
  ⟪∀ t ∈ F, s ⊆ t → ∀ u ∈ F, u ⊆ v → ∀ k ∈ ω,
    fseq_end_sat_l(ω, u, t, k) → ¬ Formula.satisfies_orderedPairMem_iff(t, k, A)⟫

variable {I} {ω J F B R D P Q A s t v i k : M.Domain}

namespace Site
variable (L : Site I ω J F D)
include L

/-- 在完整树上直接剪枝，保留树干以下的单枝。 -/
theoremₛ thin_rows_l (a : SmallRows_l I ω J F A) (p : Lp_tree_d I ω J F P s) :
    ∃ Q, Lp_tree_d I ω J F Q s ∧ Q ⊑ P ∧ ∀ v, M.mem v Q → Lp_pass_d I ω F A s v := by
  have z := L.zf
  letₛ Q := ⟪v ∈ P | Lp_pass_d(ω, F, A, s, v)⟫ using I
  have sub : Q ⊑ P := fun v h => ((hQ v).mp h).1
  have ok (v) (m : M.mem v Q) := ((hQ v).mp m).2
  refine ⟨Q, ⟨⟨fun v m => p.1.1 v (sub _ m), ?_⟩, ?_,
    fun v m => p.2.2.1 v (sub _ m), ?_⟩, sub, ok⟩
  · intro v m w f d
    exact (hQ _).mpr ⟨p.1.2 v (sub _ m) w f d,fun t ft st u fu uw =>
      ok v m t ft st u fu (sub_trans_l uw d)⟩
  · refine (hQ s).mpr ⟨p.2.1,?_⟩
    intro t _ st u _ us k _ edge
    exact (L.proper_step_l edge (sub_trans_l us st)).elim
  · intro t m st X x
    have ft := p.1.1 _ (sub _ m)
    obtain ⟨Y,y,cover⟩ := a t ft
    obtain ⟨Z,hZ,union⟩ := L.ideal.1.2.2.2 X Y x y
    obtain ⟨k,hk,miss,u,pu,edge⟩ := p.2.2.2 t (sub _ m) st Z hZ
    refine ⟨k,hk,fun h => miss ((union _).mpr (Or.inl h)),u,(hQ u).mpr ⟨pu,?_⟩,edge⟩
    intro r fr sr v fv vu l hl last hit
    rcases L.step_cases_l edge fv vu with vt | rfl
    · exact ok t m r fr sr v fv vt l hl last hit
    · obtain ⟨rfl,rfl⟩ := fseq_end_unique_l I L.ext edge last
      exact miss ((union _).mpr (Or.inr (cover _ hk hit)))

theoremₛ stem_mono_l (p : Lp_tree_d I ω J F P s) (q : Lp_tree_d I ω J F Q t) (sub : Q ⊑ P) :
    s ⊑ t := by
  obtain ⟨T,b,r,c⟩ := L.cone_l p
  obtain ⟨V,d,h,e⟩ := L.cone_l q
  exact r.2 _ (((L.close_iff_l d b e c).mpr sub) _ h.1)

end Site

variable {U : M.Domain → Prop}

/-- G 实际遇到一路避开 A 的树。只有 A 是地面集合时才应用泛性。 -/
theoremₛ Lv_site_d.meet_rows_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U) (a : SmallRows_l I ω J F A) :
    ∃ P, U P ∧ ∃ s, Lp_tree_d I ω J F P s ∧ ∀ v, M.mem v P → Lp_pass_d I ω F A s v := by
  have z := ZFC.models_zf_l Z
  obtain ⟨D,L⟩ := site.cones_l Z
  letₛ X := ⟪P ∈ B | ∃ s, Lp_tree_d(ω, J, F, P, s) ∧
    ∀ v ∈ P, Lp_pass_d(ω, F, A, s, v)⟫ using I
  obtain ⟨p,h⟩ := G.inhabited
  obtain ⟨P,g,r⟩ := site.order_l.meet_l z G h (D := X) (by
    intro T m _
    obtain ⟨t,ht⟩ := (all _).mp m
    obtain ⟨Q,q,sub,ok⟩ := L.thin_rows_l a ht
    have b := (all _).mpr ⟨t,q⟩
    exact ⟨Q,b,sub,(hX Q).mpr ⟨b,t,q,ok⟩⟩)
  exact ⟨P,g,((hX P).mp r).2⟩

/-- 一棵已选完整树的树干在 i 上已有值 k。t 恰是此前的完整历史。 -/
defₛ Lp_step_l (I : kpair_convention_l.Interpretation M) (ω J F : M.Domain) (U : M.Domain → Prop) (i t k : M.Domain) : Prop :=
  ∃ P, U P ∧ ∃ v, Lp_tree_d I ω J F P v ∧ M.PairMember I i k v ∧ M.IsRestrictionOf I t v i

private theorem cut_sub_l {v t i : M.Domain} (h : M.IsRestrictionOf I t v i) : t ⊑ v := by
  intro u m
  obtain ⟨a,x,c⟩ := h.1 u m
  obtain ⟨w,d,y⟩ := ((h.2 a x).mp ⟨u,c,m⟩).2
  exact I.unique d c ▸ y

theoremₛ Lp_step_l.history_l (site : Lv_site_d I ω J F B R)
    (Z : M.Models ZFC) (h : Lp_step_l I ω J F U i t k) :
    M.mem i ω ∧ M.mem k ω ∧ M.mem t F ∧ M.IsSetFunctionFromTo I t i ω := by
  obtain ⟨_,_,v,r,d,cut⟩ := h
  obtain ⟨j,hj,fn⟩ := (site.2.2.2.1 v).mp (r.1.1 _ r.2.1)
  have ord := site.1.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))
  have m := fn.input_mem_of_pairMember d
  have f := cut.isSetFunctionFromTo fn ((ord.mem hj).transitive i m)
  have w := ord.transitive j hj i m
  exact ⟨w,fn.output_mem_of_pairMember d,(site.2.2.2.1 t).mpr ⟨i,w,f⟩,f⟩

/-- 每个模型内部的位置都有一棵选中树的树干越过它。 -/
theoremₛ Lv_site_d.step_exists_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U) (hi : M.mem i ω) :
    ∃ t k, Lp_step_l I ω J F U i t k := by
  have z := ZFC.models_zf_l Z
  obtain ⟨p,h⟩ := G.inhabited
  obtain ⟨C,fresh,read⟩ := site.stems_l Z all (G.proper _ h).1
  obtain ⟨k,_,P,g,label⟩ := fresh.1.seen_total_l site.order_l G h z i hi
  obtain ⟨v,r,d⟩ := (read P (G.proper _ g).1 i k).mp label
  letₛ t := ⟪v ↾ i⟫ using I
  exact ⟨t,k,P,g,v,r,d,ht⟩

/-- 若选中一棵已经剪好的树，则其树干长度本身就能作为截止点。 -/
theoremₛ Lv_site_d.before_stem_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U)
    (p : U P) (h : Lp_tree_d I ω J F P s) {m} (hm : M.mem m ω)
    (fs : M.IsSetFunctionFromTo I s m ω) (pass : ∀ v, M.mem v P → Lp_pass_d I ω F A s v) :
    ∀ i t k, Lp_step_l I ω J F U i t k → M.PairMember I t k A → M.mem i m := by
  obtain ⟨D,L⟩ := site.cones_l Z
  intro i t k step hit
  have ⟨hi,hk,ft,fn⟩ := step.history_l site Z
  rcases ord_cases_l L.ord hm hi with le | lt
  · obtain ⟨Q,q,r,b,d,cut⟩ := step
    obtain ⟨T,g,tp,tq⟩ := site.order_l.directed_l G p q
    obtain ⟨v,tree⟩ := (all T).mp (G.proper _ g).1
    have pv := tp v tree.2.1
    have fv := tree.1.1 _ tree.2.1
    have sv := L.stem_mono_l h tree tp
    have rv := L.stem_mono_l b tree tq
    have tv := sub_trans_l (cut_sub_l cut) rv
    obtain ⟨j,_,f⟩ := (L.seq v).mp fv
    have st := sub_fn_l fs.1 f.1 fs.2.1 fn.2.1 sv tv le
    have val := lift_entry_l rv d
    obtain ⟨y,_,u,fu,last,uv⟩ := L.first_l ft fv fn.2.1 f.2.1 tv (f.input_mem_of_pairMember val)
    obtain rfl := f.1.2 i y k (lift_entry_l uv (L.end_digit_l fn.2.1 last)) val
    exact (pass v pv t ft st u fu uv _ hk last hit).elim
  · exact lt

/-- 任意同一泛型中的步都接受同一行界。先在滤子内取共同加强，
再沿其树干找到历史 t 后的那一条边。 -/
theoremₛ Lv_site_d.escape_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U) (a : SmallRows_l I ω J F A) :
    ∃ m, M.mem m ω ∧ ∀ i t k, Lp_step_l I ω J F U i t k → M.PairMember I t k A → M.mem i m := by
  obtain ⟨P,p,s,h,pass⟩ := site.meet_rows_l Z all G a
  obtain ⟨m,hm,fs⟩ := (site.2.2.2.1 s).mp (h.1.1 _ h.2.1)
  exact ⟨m,hm,site.before_stem_l Z all G p h hm fs pass⟩

/-- 两份泛型步若读的是同一处，则此前历史和本位值都完全相同。 -/
theoremₛ Lp_step_l.unique_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U)
    {t' k'} (h : Lp_step_l I ω J F U i t k) (g : Lp_step_l I ω J F U i t' k') :
    t = t' ∧ k = k' := by
  obtain ⟨D,L⟩ := site.cones_l Z
  obtain ⟨_,_,_,ft⟩ := h.history_l site Z
  obtain ⟨_,_,_,ft'⟩ := g.history_l site Z
  obtain ⟨P,p,r,u,d,c⟩ := h
  obtain ⟨Q,q,s,v,w,b⟩ := g
  obtain ⟨T,j,l,m⟩ := site.order_l.directed_l G p q
  obtain ⟨a,y⟩ := (all _).mp (G.proper _ j).1
  have ra := L.stem_mono_l u y l
  have sa := L.stem_mono_l v y m
  have ta := sub_trans_l (cut_sub_l c) ra
  have ua := sub_trans_l (cut_sub_l b) sa
  have fn := L.node_fn_l (y.1.1 _ y.2.1)
  exact ⟨sub_eq_l L.ext (sub_fn_l ft.1 fn ft.2.1 ft'.2.1 ta ua (sub_refl_l _))
    (sub_fn_l ft'.1 fn ft'.2.1 ft.2.1 ua ta (sub_refl_l _)),
    fn.2 _ _ _ (lift_entry_l ra d) (lift_entry_l sa w)⟩

/-- 把单值预测改为包含所有更小值的候选表，以便同时给出严格下界。 -/
theoremₛ Lv_site_d.lower_table_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    {H} (fn : M.IsSetFunctionFromTo I H F ω) :
    ∃ A, SmallRows_l I ω J F A ∧ ∀ t k y, M.mem t F → M.mem k ω →
      M.PairMember I t y H → ¬ M.PairMember I t k A → M.mem y k := by
  have z := ZFC.models_zf_l Z
  have o := site.1.isOrdinal (ZF.modelsKP z)
  letₛ A := ⟪t, k ∈ (F ∪ ω as W) | ∃ y ∈ ω, ⟨t, y⟩[_] ∈ H ∧ (k ∈ y ∨ k = y)⟫ using I with hA, rel
  have small : SmallRows_l I ω J F A := by
    intro t ft
    obtain ⟨y,hy,ty⟩ := fn.2.2 t ft
    obtain ⟨d,sd,hd⟩ := site.1.1.2 y hy
    have tiny := (contains_finite_iff_l I z site.1 site.2.1).mp site.2.2.1 d
      (o.transitive _ hd) ⟨d,hd,ZF.exists_inclusionInjection z I (sub_refl_l _)⟩
    refine ⟨d,tiny,?_⟩
    intro k _ hit
    obtain ⟨_,_,y',_,p,q⟩ := (rel _ _).mp hit
    obtain rfl := fn.1.2 _ _ _ ty p
    rcases q with h | rfl
    · exact (sd k).mpr (Or.inl h)
    · exact succ_mem_l sd
  refine ⟨A,small,?_⟩
  intro t k y ft hk val safe
  have hy := fn.output_mem_of_pairMember val
  have miss (p : M.mem k y ∨ k = y) := safe ((rel _ _).mpr
    ⟨(hW _).mpr (Or.inl ft),(hW _).mpr (Or.inr hk),y,hy,val,p⟩)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (o.mem hk) (o.mem hy) with eq | lt | gt
  · exact (miss (Or.inr eq)).elim
  · exact (miss (Or.inl lt)).elim
  · exact gt

/-- 晚于同一内部界时，泛型下一位严格大于由全部前史计算的旧上界。 -/
theoremₛ Lv_site_d.dominate_history_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U)
    {H} (fn : M.IsSetFunctionFromTo I H F ω) :
    ∃ m, M.mem m ω ∧ ∀ i t k y, Lp_step_l I ω J F U i t k →
      ¬ M.mem i m → M.PairMember I t y H → M.mem y k := by
  obtain ⟨A,small,miss⟩ := site.lower_table_l Z fn
  obtain ⟨m,hm,avoid⟩ := site.escape_l Z all G small
  refine ⟨m,hm,?_⟩
  intro i t k y step late val
  obtain ⟨_,hk,ft,_⟩ := step.history_l site Z
  exact miss t k y ft hk val (fun h => late (avoid i t k step h))

variable {z : M.Models ZF} {b} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U

/-- 固定有序对的编码公式后，两个解释在每个三元组上实质相同。 -/
private theorem pair_same_l (A D : kpair_convention_l.Interpretation M) : A = D := by
  have h : A.Codes = D.Codes := by
    funext p i j
    let ρ : Env M 3 := ((⟨fun _ => p,fun _ => p⟩ : Env M 1).push i).push j
    exact propext ((A.realizes ρ (.bound 2) (.bound 1) .newest).symm.trans
      (D.realizes ρ (.bound 2) (.bound 1) .newest))
  cases A
  cases D
  cases h
  rfl

/-- 用商扩张中的函数解释旧历史。两侧要求的是同一张限制图。 -/
theoremₛ World.step_iff_l (W : World z B R U b e) (Z : M.Models ZFC)
    (site : Lv_site_d I ω J F B R) (all : Lp_family_d I ω J F B)
    {f : (E).Domain} (fn : (E).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W.zf)) f (e ω) (e ω))
    (read : ∀ i x, Entry_d E (e i) (e x) f ↔
      ∃ P, U P ∧ ∃ v, Lp_tree_d I ω J F P v ∧ M.PairMember I i x v)
    (hi : M.mem i ω) :
    Lp_step_l I ω J F U i t k ↔ (E).IsRestrictionOf (kp_pair_l (ZF.modelsKP W.zf)) (e t) f (e i) ∧
      Entry_d E (e i) (e k) f := by
  have same := pair_same_l I (kp_pair_l (ZF.modelsKP z))
  subst I
  let I := kp_pair_l (ZF.modelsKP z)
  have forward {s x} (step : Lp_step_l I ω J F U i s x) :
      (E).IsRestrictionOf (kp_pair_l (ZF.modelsKP W.zf)) (e s) f (e i) ∧
        Entry_d E (e i) (e x) f := by
    obtain ⟨_,_,_,past⟩ := step.history_l site Z
    obtain ⟨P,p,v,h,kx,c⟩ := step
    refine ⟨⟨?_,?_⟩,(read i x).mpr ⟨P,p,v,h,kx⟩⟩
    · intro a m
      obtain ⟨u,w,rfl⟩ := (W.full s a).mp m
      obtain ⟨j,y,code⟩ := c.1 u w
      exact ⟨e j,e y,image_kpair_l (N := E) e W.full code⟩
    · intro a y
      rw [show (E).PairMember (kp_pair_l (ZF.modelsKP W.zf)) a y (e s) ↔ _ from
        image_entries_l (N := E) e W.full c.1 a y]
      have entry {j d} (hjd : M.PairMember I j d s) : Entry_d E (e j) (e d) f :=
        (read _ _).mpr ⟨P,p,v,h,((c.2 _ _).mp hjd).2⟩
      constructor
      · rintro ⟨j,d,q,rfl,rfl⟩
        exact ⟨(W.member_l i j).mp (past.input_mem_of_pairMember q),entry q⟩
      · rintro ⟨m,g⟩
        obtain ⟨j,u,rfl⟩ := (W.full i a).mp m
        obtain ⟨d,_,q⟩ := past.2.2 j u
        exact ⟨j,d,q,rfl,fn.1.2 _ _ _ (entry q) g⟩
  refine ⟨forward,fun ⟨cut,value⟩ => ?_⟩
  obtain ⟨s,y,step⟩ := site.step_exists_l Z all W.generic hi
  obtain ⟨c,v⟩ := forward step
  obtain rfl := W.inj (c.eq W.zf.1 cut)
  obtain rfl := W.inj (fn.1.2 _ _ _ v value)
  exact step

end YesMetaZFC.Model.Forcing.Internal.Laver
