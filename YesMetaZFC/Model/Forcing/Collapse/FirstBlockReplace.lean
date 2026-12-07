import YesMetaZFC.Model.Forcing.Collapse.FirstBlockAbsorb

/-! # 在原乘积的条件图中只替换首块 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 非空条件的首块由原限制取出，剩余各行照录。空条件读作目标正锥的顶。 -/
noncomputable def Fr_step_d (o n C F d p v : M.Domain) : Prop :=
  (p = o ∧ v = d) ∨ ∃ x y q s r,
    M.mem x C ∧ M.IsRestrictionOf I x p n ∧ KPair_d M y q s ∧
      Entry_d M x y F ∧ KPair_d M v q r ∧ Ft_join_d n s p r

private noncomputable def fr_step_s : BinarySchema 5 := {code := closedₛ set[7] ⟪
      (⌜(.bound 1 : Term 7)⌝ₛ = ⌜(.bound 2 : Term 7)⌝ₛ ∧
        ⌜(.newest : Term 7)⌝ₛ = ⌜(.bound 3 : Term 7)⌝ₛ) ∨
      (∃ x y q s r,
        x ∈ ⌜(.bound 5 : Term 7)⌝ₛ ∧
        ⌜(Formula.isRestriction kpair_convention_l)⌝ₚ(x,⌜(.bound 1 : Term 7)⌝ₛ,⌜(.bound 4 : Term 7)⌝ₛ) ∧
        ⌜kpair0_m⌝ₚ(y,q,s) ∧ ⌜entry_m⌝ₚ(x,y,⌜(.bound 6 : Term 7)⌝ₛ) ∧
        ⌜kpair0_m⌝ₚ(⌜(.newest : Term 7)⌝ₛ,q,r) ∧
        ⌜ft_join_m⌝ₚ(⌜(.bound 4 : Term 7)⌝ₛ,s,⌜(.bound 1 : Term 7)⌝ₛ,r))⟫}
private theorem fr_step_sat_l {o n C F d : M.Domain} (p v : M.Domain) :
    fr_step_s.denote ⟨fun i => [o,d,n,C,F].get i,fun _ => o⟩ p v ↔ Fr_step_d Z o n C F d p v := by
  simp only [fr_step_s,schema_eval,Fr_step_d,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken,
    Formula.satisfies_isRestriction_iff I,kpair0_sat_l Z.1,entry_sat_l M Z.1,ft_join_sat_l Z.1]
  rfl

noncomputable def Fr_tail_d (n p q : M.Domain) : Prop :=
  ∀ i s, ¬ M.mem i n → Entry_d M i s q →
    ∃ t, Entry_d M i t p ∧ M.MemberSubset s t

theorem fr_order_l {n p q x y : M.Domain}
    (xp : M.IsRestrictionOf I x p n) (yq : M.IsRestrictionOf I y q n) :
    Fp_le_d I p q ↔ Fp_le_d I x y ∧ Fr_tail_d n p q := by
  constructor
  · intro h
    exact ⟨fun i s is => by
      obtain_dep ⟨hi,is⟩ := (yq.2 i s).mp is
      obtain_dep ⟨t,it,st⟩ := h i s is
      exact ⟨t,(xp.2 i t).mpr ⟨hi,it⟩,st⟩,fun i s _ is => h i s is⟩
  · rintro ⟨front,tail⟩ i s is
    by_cases hi : M.mem i n
    · obtain_dep ⟨t,it,st⟩ := front i s ((yq.2 i s).mpr ⟨hi,is⟩)
      exact ⟨t,((xp.2 i t).mp it).2,st⟩
    · exact tail i s hi is

theorem fr_join_tail_l {n p q x : M.Domain}
    (hx : M.IsDomainOf I n x) (j : Ft_join_d n x p q) :
    ∀ i s, ¬ M.mem i n → (Entry_d M i s p ↔ Entry_d M i s q) := by
  intro i s hi
  exact ⟨fun is => (j.2 i s).mpr (Or.inr ⟨hi,is⟩),fun is =>
    ((j.2 i s).mp is).elim (fun h => (hi ((hx i).mpr ⟨s,h⟩)).elim) And.right⟩

private theorem fr_tail_move_l {n p q r s x y : M.Domain}
    (hx : M.IsDomainOf I n x) (hy : M.IsDomainOf I n y)
    (j : Ft_join_d n x p r) (k : Ft_join_d n y q s) :
    Fr_tail_d n p q ↔ Fr_tail_d n r s := by
  have e := fr_join_tail_l Z hx j
  have f := fr_join_tail_l Z hy k
  constructor
  · intro h i a hi ha
    obtain_dep ⟨b,hb,ab⟩ := h i a hi ((f i a hi).mpr ha)
    exact ⟨b,(e i b hi).mp hb,ab⟩
  · intro h i a hi ha
    obtain_dep ⟨b,hb,ab⟩ := h i a hi ((f i a hi).mp ha)
    exact ⟨b,(e i b hi).mpr hb,ab⟩

/-- 同一首块图直接作用于全乘积或定长前缀。正长度条件的原尾行和长度逐字保持。 -/
theorem fp_first_replace_l {ω η o n C S Q T A B P R U V F a d r₀ q₀ s₀ : M.Domain}
    (hw : M.IsOmega ω) (ho : ∀ x, ¬ M.mem x o) (hn : M.mem n ω) (succ : M.SuccessorOf n o)
    (first : Fp_prefix_d Z ω η n C S)
    (presentation : Fp_product_d Z ω η P R ∨ ∃ l, M.mem l ω ∧ Fp_prefix_d Z ω η l P R)
    (OP : Cond_order_d M P R P) (OU : Cond_order_d M U V U)
    (small : Prod_d Z Q T C S A B) (joint : Prod_d Z Q T P R U V)
    (map : Dmap_at_d C S C A B A F a)
    (ha : M.mem a A) (ad : KPair_d M a q₀ s₀) (dd : KPair_d M d q₀ r₀)
    (hr₀ : M.mem r₀ P) (cut₀ : M.IsRestrictionOf I s₀ r₀ n)
    (tailTop : ∀ p, M.mem p P → Fr_tail_d n p r₀) :
    ∃ g, Dmap_at_d P R P U V U g d ∧
      ∀ p v, Entry_d M p v g ↔ M.mem p P ∧ Fr_step_d Z o n C F d p v := by
  have shape p (hp : M.mem p P) : ∃ m, M.mem m ω ∧ Fp_at_d I ω η m p := by
    rcases presentation with h | ⟨m,hm,h⟩
    · exact (h.conditions p).mp hp
    · exact ⟨m,hm,(h.conditions p).mp hp⟩
  have closed {p s m} (hp : M.mem p P) (fp : Fp_at_d I ω η m p)
      (hm : M.mem m ω) (fs : Fp_at_d I ω η m s) : M.mem s P := by
    rcases presentation with h | ⟨l,_,h⟩
    · exact (h.conditions s).mpr ⟨m,hm,fs⟩
    · have eq := Z.1.eq_of_same_members m l fun i => (fp.domain i).trans (((h.conditions p).mp hp).domain i).symm
      exact (h.conditions s).mpr (eq ▸ fs)
  have ord p q (hp : M.mem p P) (hq : M.mem q P) : Entry_d M p q R ↔ Fp_le_d I p q := by
    have pr : Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ Fp_le_d I p q := by
      rcases presentation with h | ⟨_,_,h⟩
      · exact h.order p q
      · exact h.order p q
    exact pr.trans ⟨fun h => h.2.2,fun h => ⟨hp,hq,h⟩⟩
  have nz {x X} (hx : M.mem x X) : x ≠ X := fun h =>
    KP.mem_irrefl_d (ZF.modelsKP Z) X (h ▸ hx)
  have domain {x} (hx : M.mem x C) : M.IsDomainOf I n x := ((first.conditions x).mp hx).domain
  have active {x p} (hx : M.mem x C) (cut : M.IsRestrictionOf I x p n) : p ≠ o := by
    obtain_dep ⟨s,os⟩ := (domain hx o).mp succ.predecessor_mem
    intro e
    obtain_dep ⟨u,_,hu⟩ := ((cut.2 o s).mp os).2
    exact ho u (e ▸ hu)
  have polar {p} (hp : M.mem p P) (pt : p ≠ o) :
      ∃ x, M.mem x C ∧ M.IsRestrictionOf I x p n := by
    obtain_dep ⟨m,hm,fp⟩ := shape p hp
    have sub : M.MemberSubset n m := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n hn m hm with eq | lt | gt
      · exact fun i hi => (eq i).mp hi
      · exact (hw.members_areOrdinals (ZF.modelsKP Z) m hm).transitive n lt
      · rcases (succ m).mp gt with h | h
        · exact (ho m h).elim
        · have e := Z.1.eq_of_same_members m o h
          refine (pt (Z.1.eq_of_same_members p o fun v => iff_of_false ?_ (ho v))).elim
          intro vp
          obtain_dep ⟨i,s,pair⟩ := fp.function.1 v vp
          exact ho i (e ▸ (fp.domain i).mpr ⟨s,⟨v,pair,vp⟩⟩)
    obtain_dep ⟨x,cut,fx⟩ := fp.restrict_l Z sub
    exact ⟨x,(first.conditions x).mpr fx,cut⟩
  have join {p x y} (hp : M.mem p P) (hx : M.mem x C) (cut : M.IsRestrictionOf I x p n)
      (hy : M.mem y C) : ∃ r, M.mem r P ∧ Ft_join_d n y p r := by
    obtain_dep ⟨m,hm,fp⟩ := shape p hp
    have sub i (hi : M.mem i n) : M.mem i m := by
      obtain_dep ⟨s,is⟩ := (domain hx i).mp hi
      exact (fp.domain i).mpr ⟨s,((cut.2 i s).mp is).2⟩
    obtain_dep ⟨r,fr,_,_,read⟩ := fp.splice_l Z ((first.conditions y).mp hy) sub
    exact ⟨r,closed hp fp hm fr,fr.function.1,read⟩
  obtain ⟨hq₀,hs₀⟩ := small.components_l Z ha ad
  have hd := (joint.pair d).mpr ⟨q₀,hq₀,r₀,hr₀,dd⟩
  have total p (hp : M.mem p P) : ∃ v, M.mem v U ∧ Fr_step_d Z o n C F d p v := by
    by_cases ht : p = o
    · exact ⟨d,hd,Or.inl ⟨ht,rfl⟩⟩
    obtain_dep ⟨x,hx,cut⟩ := polar hp ht
    obtain_dep ⟨y,xy⟩ := map.total x hx (nz hx)
    obtain_dep ⟨q,hq,s,hs,ys⟩ := (small.pair y).mp (map.domain x y xy).2.2.1
    obtain_dep ⟨r,hr,j⟩ := join hp hx cut hs
    obtain_dep ⟨v,pair⟩ := (I).total q r
    exact ⟨v,(joint.pair v).mpr ⟨q,hq,r,hr,pair⟩,Or.inr ⟨x,y,q,s,r,hx,cut,ys,xy,pair,j⟩⟩
  have unique p v w (hv : Fr_step_d Z o n C F d p v) (hw' : Fr_step_d Z o n C F d p w) : v = w := by
    rcases hv with ⟨ep,ev⟩ | ⟨x,y,q,s,r,hx,cut,ys,xy,vr,j⟩
    · rcases hw' with ⟨_,ew⟩ | ⟨x,_,_,_,_,hx,cut,_⟩
      · exact ev.trans ew.symm
      · exact (active hx cut ep).elim
    rcases hw' with ⟨ep,_⟩ | ⟨x',y',q',s',r',hx',cut',ys',xy',wr',j'⟩
    · exact (active hx cut ep).elim
    have eq := entry_ext_l M Z.1 cut.1 cut'.1 fun i t => (cut.2 i t).trans (cut'.2 i t).symm
    subst x'
    have e := map.functional x y y' xy xy'
    subst y'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ys ys'
    exact (I).unique vr ((j.unique_l Z.1 j').symm ▸ wr')
  let ρ : Env M 5 := ⟨fun i => [o,d,n,C,F].get i,fun _ => o⟩
  have sat p v : fr_step_s.denote ρ p v ↔ Fr_step_d Z o n C F d p v := fr_step_sat_l Z p v
  obtain_dep ⟨g,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I fr_step_s ρ (source := P) (target := U)
    (fun p hp => (total p hp).elim fun v h => ⟨v,(sat p v).mpr h.2⟩)
    (fun p _ v w vp wp => unique p v w ((sat p v).mp vp) ((sat p w).mp wp))
    (fun p v hp hv => (total p hp).elim fun w h => unique p w v h.2 ((sat p v).mp hv) ▸ h.1)
  have graph p v := (read p v).trans (and_congr_right fun _ => sat p v)
  have proper {p v} (pv : Entry_d M p v g) : M.mem p P ∧ M.mem v U :=
    ⟨fn.input_mem_of_pairMember pv,fn.output_mem_of_pairMember pv⟩
  have moveOrder {a b x y q r s t p p' v w : M.Domain}
      (ha : M.mem a P) (hb : M.mem b P) (hv : M.mem v U) (hw' : M.mem w U)
      (xy : KPair_d M x q s) (yy : KPair_d M y r t)
      (vq : KPair_d M v q a) (wr : KPair_d M w r b)
      (hx : M.mem x A) (hy : M.mem y A) (j : Ft_join_d n s p a) (k : Ft_join_d n t p' b) :
      Entry_d M v w V ↔ Entry_d M x y B ∧ Fr_tail_d n p p' := by
    have hs := domain (small.components_l Z hx xy).2
    have ht := domain (small.components_l Z hy yy).2
    exact (joint.pair_order_l Z hv hw' vq wr).trans ((and_congr_right fun _ =>
      (ord a b ha hb).trans ((fr_order_l Z
        (j.prefix_l Z ((first.conditions _).mp (small.components_l Z hx xy).2).function.1 hs)
        (k.prefix_l Z ((first.conditions _).mp (small.components_l Z hy yy).2).function.1 ht)).trans
        (and_congr_right fun _ => (fr_tail_move_l Z hs ht j k).symm))).trans
      ⟨fun ⟨h,hs',ue⟩ => ⟨(small.pair_order_l Z hx hy xy yy).mpr
        ⟨h,(first.order s t).mpr ⟨(small.components_l Z hx xy).2,(small.components_l Z hy yy).2,hs'⟩⟩,ue⟩,
       fun ⟨h,ue⟩ => let b := (small.pair_order_l Z hx hy xy yy).mp h
         ⟨b.1,((first.order s t).mp b.2).2.2,ue⟩⟩)
  have range p v (pv : Entry_d M p v g) : Below_d M U V U v d := by
    have hv := (proper pv).2
    refine ⟨hv,nz hv,?_⟩
    obtain_dep ⟨hp,h⟩ := (graph p v).mp pv
    rcases h with ⟨e,ev⟩ | ⟨x,y,q,s,r,hx,cut,ys,xy,vr,j⟩
    · exact ev.symm ▸ OU.refl d hd
    have hy := (map.domain x y xy).2.2.1
    have hr := (joint.components_l Z hv vr).2
    have hs := domain (small.components_l Z hy ys).2
    have read := (small.pair_order_l Z hy ha ys ad).mp (map.range x y xy).2.2
    have le := (fr_order_l Z (j.prefix_l Z ((first.conditions _).mp (small.components_l Z hy ys).2).function.1 hs) cut₀).mpr
      ⟨((first.order s s₀).mp read.2).2.2,fun i u hi hu => by
        obtain_dep ⟨t,ht,ut⟩ := tailTop p hp i u hi hu
        exact ⟨t,(fr_join_tail_l Z hs j i t hi).mp ht,ut⟩⟩
    exact (joint.pair_order_l Z hv hd vr dd).mpr ⟨read.1,(ord r r₀ hr hr₀).mpr le⟩
  have mono p p' v w (pv : Entry_d M p v g) (qw : Entry_d M p' w g) (le : Entry_d M p p' R) :
      Entry_d M v w V := by
    have pp := (proper pv).1
    have pp' := (proper qw).1
    rcases ((graph p' w).mp qw).2 with ⟨ep',ew⟩ | ⟨x',y',q',s',r',hx',cut',ys',xy',wr',j'⟩
    · exact ew.symm ▸ (range p v pv).2.2
    rcases ((graph p v).mp pv).2 with ⟨ep,ev⟩ | ⟨x,y,q,s,r,hx,cut,ys,xy,vr,j⟩
    · obtain_dep ⟨u,ou⟩ := (domain hx' o).mp succ.predecessor_mem
      obtain_dep ⟨t,ot,_⟩ := (ord p p' pp pp').mp le o u ((cut'.2 o u).mp ou).2
      obtain_dep ⟨b,_,hb⟩ := ot
      exact (ho b (ep ▸ hb)).elim
    have hy := (map.domain x y xy).2.2.1
    have hy' := (map.domain x' y' xy').2.2.1
    have hv := (proper pv).2
    have hw' := (proper qw).2
    obtain_dep ⟨l,u⟩ := (fr_order_l Z cut cut').mp ((ord p p' pp pp').mp le)
    exact (moveOrder (joint.components_l Z hv vr).2 (joint.components_l Z hw' wr').2
      hv hw' ys ys' vr wr' hy hy' j j').mpr ⟨
        map.mono _ _ _ _ xy xy' ((first.order x x').mpr ⟨hx,hx',l⟩),u⟩
  have self {x p} (hp : M.mem p P) (cut : M.IsRestrictionOf I x p n) : Ft_join_d n x p p := by
    obtain_dep ⟨_,_,fp⟩ := shape p hp
    refine ⟨fp.function.1,fun i s => ⟨?_,?_⟩⟩
    · intro is
      by_cases hi : M.mem i n
      · exact Or.inl ((cut.2 i s).mpr ⟨hi,is⟩)
      · exact Or.inr ⟨hi,is⟩
    · exact fun h => h.elim (fun hx => ((cut.2 i s).mp hx).2) And.right
  have extend {p p' x} (hx : M.mem x C)
      (cut : M.IsRestrictionOf I x p' n) (le : Fp_le_d I p p') : p ≠ o := by
    obtain_dep ⟨s,os⟩ := (domain hx o).mp succ.predecessor_mem
    obtain_dep ⟨t,ot,_⟩ := le o s ((cut.2 o s).mp os).2
    obtain_dep ⟨a,_,ha⟩ := ot
    exact fun e => ho a (e ▸ ha)
  have anyZero {p t} (hp : M.mem p P) (ht : M.mem t P) (e : t = o) :
      Entry_d M p t R :=
    (ord p t hp ht).mpr fun _ _ ⟨a,_,ha⟩ => (ho a (e ▸ ha)).elim
  have compat p p' v w (pv : Entry_d M p v g) (qw : Entry_d M p' w g) (cmp : Cmp_d M U V U v w) :
      Cmp_d M P R P p p' := by
    have pp := (proper pv).1
    have pp' := (proper qw).1
    rcases ((graph p v).mp pv).2 with ⟨e,_⟩ | ⟨x,y,q,s,r,hx,cut,ys,xy,vr,j⟩
    · exact ⟨p',⟨pp',nz pp',anyZero pp' pp e⟩,OP.refl p' pp'⟩
    rcases ((graph p' w).mp qw).2 with ⟨e,_⟩ | ⟨x',y',q',s',r',hx',cut',ys',xy',wr',j'⟩
    · exact ⟨p,⟨pp,nz pp,OP.refl p pp⟩,anyZero pp pp' e⟩
    have hv := (proper pv).2
    have hw' := (proper qw).2
    have hy := (map.domain x y xy).2.2.1
    have hy' := (map.domain x' y' xy').2.2.1
    have hr := (joint.components_l Z hv vr).2
    have hr' := (joint.components_l Z hw' wr').2
    obtain_dep ⟨w₁,hv₁,hw₁⟩ := cmp
    obtain_dep ⟨q₁,hq₁,t,ht,wt⟩ := (joint.pair w₁).mp hv₁.1
    have hs := (small.components_l Z hy ys).2
    have rt := ((joint.pair_order_l Z hv₁.1 hv wt vr).mp hv₁.2.2).2
    obtain_dep ⟨s₁,hs₁,cut₁⟩ := polar ht (extend hs
      (j.prefix_l Z ((first.conditions s).mp hs).function.1 (domain hs)) ((ord t r ht hr).mp rt))
    obtain ⟨y₁,ys₁⟩ := (I).total q₁ s₁
    have hy₁ := (small.pair y₁).mpr ⟨q₁,hq₁,s₁,hs₁,ys₁⟩
    obtain_dep ⟨yx,tx⟩ := (moveOrder ht hr hv₁.1 hv ys₁ ys wt vr hy₁ hy (self ht cut₁) j).mp hv₁.2.2
    obtain_dep ⟨yx',tx'⟩ := (moveOrder ht hr' hv₁.1 hw' ys₁ ys' wt wr' hy₁ hy' (self ht cut₁) j').mp hw₁
    obtain_dep ⟨x₁,le,le'⟩ := map.compat _ _ _ _ xy xy' ⟨y₁,⟨hy₁,nz hy₁,yx⟩,yx'⟩
    obtain_dep ⟨u,hu,ju⟩ := join ht hs₁ cut₁ le.1
    have cu := ju.prefix_l Z ((first.conditions x₁).mp le.1).function.1 (domain le.1)
    have lower {p x} (hp : M.mem p P) (cx : M.IsRestrictionOf I x p n) (xl : Entry_d M x₁ x S)
        (tail : Fr_tail_d n t p) : Entry_d M u p R :=
      (ord u p hu hp).mpr ((fr_order_l Z cu cx).mpr ⟨((first.order x₁ x).mp xl).2.2,fun i a hi ia => by
        obtain_dep ⟨b,ib,ab⟩ := tail i a hi ia
        exact ⟨b,(fr_join_tail_l Z (domain le.1) ju i b hi).mp ib,ab⟩⟩)
    exact ⟨u,⟨hu,nz hu,lower pp cut le.2.2 tx⟩,lower pp' cut' le' tx'⟩
  have dense v (hv : Below_d M U V U v d) :
      ∃ p w, Entry_d M p w g ∧ Entry_d M w v V := by
    obtain_dep ⟨q,hq,r,hr,vr⟩ := (joint.pair v).mp hv.1
    obtain_dep ⟨qle,rle⟩ := (joint.pair_order_l Z hv.1 hd vr dd).mp hv.2.2
    obtain_dep ⟨s,hs,cut⟩ := polar hr (extend hs₀ cut₀ ((ord r r₀ hr hr₀).mp rle))
    obtain_dep ⟨y,ys⟩ := (I).total q s
    have hy := (small.pair y).mpr ⟨q,hq,s,hs,ys⟩
    have ya := (small.pair_order_l Z hy ha ys ad).mpr ⟨qle,(first.order s s₀).mpr
      ⟨hs,hs₀,((fr_order_l Z cut cut₀).mp ((ord r r₀ hr hr₀).mp rle)).1⟩⟩
    obtain_dep ⟨x,y',xy',yle⟩ := map.dense y ⟨hy,nz hy,ya⟩
    have hx := (map.domain x y' xy').1
    have hy' := (map.domain x y' xy').2.2.1
    obtain_dep ⟨q',hq',s',hs',ys'⟩ := (small.pair y').mp hy'
    obtain_dep ⟨p,hp,pj⟩ := join hr hs cut hx
    have cp := pj.prefix_l Z ((first.conditions x).mp hx).function.1 (domain hx)
    obtain_dep ⟨t,ht,tj⟩ := join hp hx cp hs'
    obtain_dep ⟨w,wt⟩ := (I).total q' t
    have hw' := (joint.pair w).mpr ⟨q',hq',t,ht,wt⟩
    have pw := (graph p w).mpr ⟨hp,Or.inr ⟨x,y',q',s',t,hx,cp,ys',xy',wt,tj⟩⟩
    have tail : Fr_tail_d n p r := fun i a hi ia =>
      ⟨a,(fr_join_tail_l Z (domain hx) pj i a hi).mp ia,fun _ h => h⟩
    exact ⟨p,w,pw,(moveOrder ht hr hw' hv.1 ys' ys wt vr hy' hy tj (self hr cut)).mpr ⟨yle,tail⟩⟩
  exact ⟨g,dmap_local_l OU hd (fun p hp _ => (fn.2.2 p hp).imp fun _ h => h.2)
    (fun p v pv => ⟨(proper pv).1,nz (proper pv).1,(proper pv).2,nz (proper pv).2⟩)
    fn.1.2 mono compat range dense,graph⟩

end YesMetaZFC.Model.Forcing.Internal
