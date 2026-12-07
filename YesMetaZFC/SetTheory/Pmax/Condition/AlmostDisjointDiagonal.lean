import YesMetaZFC.SetTheory.Pmax.Condition.ParameterOrder
import YesMetaZFC.SetTheory.InnerModel.Relative.Admissible

section _merged_0_AlmostDisjointChoice
/-! # 规范几乎不交族的单步选择与传递末行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Co_ad_next0_d / co_ad_next0_m (ω F r) in M :=
  ⟪r ⊆ ω ∧ (∀ n ∈ ω, ∃ m ∈ r, n ∈ m) ∧
    ∀ y ∈ F, ∃ n ∈ ω, ∀ m ∈ r, m ∈ y → m ∈ n⟫

theorem co_ad_next0_delta_l {n} (ω F r : Term n) : (co_ad_next0_m ω F r).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.existsMem _ (.mem ..)))
    (.forallMem _ (.existsMem _ (.forallMem _ (.imp (.mem ..) (.mem ..))))))

noncomputable def co_ad_next_s : Delta0UnarySchema 2 := {
  code := closedₛ co_ad_next0_m (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ co_ad_next0_delta_l .. }

noncomputable def co_ad_env_l (ω F : M.Domain) : Env M 2 := ⟨Fin.cases F (fun _ => ω),fun _ => ω⟩

theorem co_ad_next_sat_l (ω F r : M.Domain) :
    co_ad_next_s.toUnarySchema.denote (co_ad_env_l ω F) r ↔ Co_ad_next0_d ω F r := by
  simp only [co_ad_next_s, schema_read]
  exact co_ad_next0_sat_l ..

/-- 取原相对构造类中与共同前缀几乎不交的最小实数。候选的性质是同一个有界公式。 -/
theorem co_ad_pick_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {ω κ a x S F : M.Domain} (ord : M.IsOrdinal κ) (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ)
    (seed : Co_parameter_seed0_d κ a x S) (candidate : ∃ r, La_d S r ∧ Co_ad_next0_d ω F r) :
    ∃ R s r, Co_seed_order0_d κ a x S R ∧ KPair_d M s S R ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨R,order,wo⟩ := co_seed_order_l kp ord seed
  obtain_dep ⟨s,tag⟩ := (kp_pair_l kp).total S R
  obtain_dep ⟨r,least⟩ := ja_order_least_l K wf sep tag (co_parameter_seed_transitive_l ord aκ xκ seed) wo order.1
    co_ad_next_s.toUnarySchema (co_ad_env_l ω F) (candidate.imp fun r h => ⟨h.1,(co_ad_next_sat_l ω F r).mpr h.2⟩)
  exact_pack ⟨R,s,r,order,tag,least⟩

section Image
variable {N : Structure.{u}} (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include ei ef k l

theorem co_ad_pick_image_l {ω κ a x S F R s r : M.Domain}
    (seed : Co_parameter_seed0_d κ a x S) (order : Co_seed_order0_d κ a x S R)
    (pair : KPair_d M s S R) (least : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r) :
    Co_parameter_seed0_d (e κ) (e a) (e x) (e S) ∧ Co_seed_order0_d (e κ) (e a) (e x) (e S) (e R) ∧
      KPair_d N (e s) (e S) (e R) ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l (e ω) (e F)) (e S) (e s) (e r) := by
  obtain ⟨seed₀,ord₀⟩ := co_seed_order_image_l e ei ef k.1 l.1 seed order
  have env : image_env_l e (co_ad_env_l ω F) = co_ad_env_l (e ω) (e F) :=
    Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  exact ⟨seed₀,ord₀,image_kpair_l e ef pair,env ▸ ja_order_least_image_l k l e ei ef co_ad_next_s least⟩

end Image

/-- 两份实际末行对共同参数和共同前缀值域作一步选择。其原实数在共同背景中相等。 -/
theorem co_ad_pick_agree_l {L N : Structure.{u}} (K : M.Models KPi) (wf : WellFounded M.mem)
    (k : L.Models KP) (l : N.Models KP) (e : L.Domain → M.Domain) (f : N.Domain → M.Domain)
    (ei : Function.Injective e) (fi : Function.Injective f)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, L.mem b a ∧ e b = y)
    (ff : ∀ a y, M.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y)
    {ω κ a x S F R s r : L.Domain} {w η b y T H V t q : N.Domain}
    (same : e ω = f w ∧ e κ = f η ∧ e a = f b ∧ e x = f y ∧ e F = f H)
    (ord : M.IsOrdinal (e κ)) (aκ : M.MemberSubset (e a) (e κ)) (xκ : M.MemberSubset (e x) (e κ))
    (seed : Co_parameter_seed0_d κ a x S) (order : Co_seed_order0_d κ a x S R)
    (tag : KPair_d L s S R) (least : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r)
    (seed' : Co_parameter_seed0_d η b y T) (order' : Co_seed_order0_d η b y T V)
    (tag' : KPair_d N t T V) (least' : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l w H) T t q) : e r = f q := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨h₀,o₀,p₀,r₀⟩ := co_ad_pick_image_l k kp e ei ef seed order tag least
  obtain_dep ⟨h₁,o₁,p₁,r₁⟩ := co_ad_pick_image_l l kp f fi ff seed' order' tag' least'
  obtain_dep ⟨sw,sk,sa,sx,sF⟩ := same
  rw [←sk,←sa,←sx] at h₁ o₁
  have se := co_parameter_seed_unique_l kp.1 h₀ h₁
  rw [←se] at o₁ p₁ r₁
  have oe := co_seed_order_unique_l kp.1 o₀ o₁
  rw [←oe] at p₁
  have pe := (kp_pair_l kp).unique p₀ p₁
  rw [←pe,←sw,←sF] at r₁
  obtain_dep ⟨G,o,w⟩ := co_seed_order_l kp ord h₀
  have eq := co_seed_order_unique_l kp.1 o o₀
  exact ja_order_least_unique_l K wf p₀ (co_parameter_seed_transitive_l ord aκ xκ h₀) (eq ▸ w) o₀.1 r₀ r₁

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AlmostDisjointChoice

section _merged_1_AlmostDisjointDiagonal
/-! # 在相对构造类内对可数前缀作实际对角选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

set_predicate Co_ad_avoid0_d / co_ad_avoid0_m (ω F c n m) in M using (Extensional M) :=
  ⟪n ∈ m ∧ ∀ y ∈ F, ∀ i ∈ ω, rd_entry0_sat_l(y,i,c) →
    (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i,n)) → m ∉ y⟫

theorem co_ad_avoid0_delta_l {n} (ω F c a b : Term n) : (co_ad_avoid0_m ω F c a b).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (.disj (.mem ..) (.atom ..)) (.neg (.mem ..))))))

set_predicate Co_ad_diagonal0_d / co_ad_diagonal0_m (ω F c m) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, Co_ad_avoid0_d(ω,F,c,n,m) ∧ ∀ q ∈ m, ¬ Co_ad_avoid0_d(ω,F,c,n,q)⟫

theorem co_ad_diagonal0_delta_l {n} (ω F c m : Term n) : (co_ad_diagonal0_m ω F c m).IsDelta0 :=
  .existsMem _ (.conj (co_ad_avoid0_delta_l ..) (.forallMem _ (.neg (co_ad_avoid0_delta_l ..))))

set_predicate Co_ad_family0_d / co_ad_family0_m (ω F) in M using (Extensional M) :=
  ⟪(∀ y ∈ F, y ⊆ ω ∧ ∀ n ∈ ω, ∃ m ∈ y, n ∈ m) ∧
    ∀ y ∈ F, ∀ v ∈ F, ¬ Formula.satisfies_extensionalEq_iff_eq(y,v) →
      ∃ b ∈ ω, ∀ m ∈ y, m ∈ v → m ∈ b⟫

/-- 实际自然数列保证计数图的值域无界。证明在良基背景中逐个去掉有限目标的末点。 -/
theorem co_ad_count_cofinal_l (K : M.Models KP) (wf : WellFounded M.mem) {ω F c : M.Domain}
    (hw : M.IsOmega ω) (count : M.IsSetInjectionFromTo (kp_pair_l K) c F ω)
    (infinite : M.CardinalLessOrEqual (kp_pair_l K) ω F) :
    ∀ n, M.mem n ω → ∃ v j, M.mem v F ∧ Rd_entry_d v j c ∧ M.mem n j := by
  let W := {x : M.Domain // M.mem x ω}
  have ow := hw.isOrdinal K
  obtain_dep ⟨z,zero,zω⟩ := hw.1.1
  let z₀ : W := ⟨z,zω⟩
  have step (a : W) : ∃ b : W, M.SuccessorOf b.val a.val := by
    obtain_dep ⟨b,ab,bw⟩ := hw.1.2 a.val a.property
    exact ⟨⟨b,bw⟩,ab⟩
  obtain_dep ⟨s,succ⟩ := Classical.axiomOfChoice step
  have injective : Function.Injective s := by
    intro a b eq
    have e : (s a).val = (s b).val := congrArg Subtype.val eq
    exact Subtype.ext ((succ a).predecessor_eq K.1 (ow.mem a.property) (e.symm ▸ succ b))
  have nz a : s a ≠ z₀ := by
    intro e
    have h : M.mem a.val z₀.val := congrArg Subtype.val e ▸ (succ a).predecessor_mem
    exact zero a.val h
  have no_bound (b : M.Domain) : M.mem b ω →
      ∀ f : W → M.Domain, Function.Injective f → (∀ i, M.mem (f i) b) → False := by
    induction b using wf.induction with
    | h b ih =>
      intro bw f fi fb
      rcases (ow.mem bw).classify K.1 with empty | ⟨a,_,ab⟩ | lim
      · exact empty (f z₀) (fb z₀)
      · have ab₀ := ab.predecessor_mem
        have aw := ow.transitive b bw a ab₀
        have lower (g : W → M.Domain) (gi : Function.Injective g) (gb : ∀ i, M.mem (g i) b)
            (ga : ∀ i, g i ≠ a) : False := ih a ab₀ aw g gi fun i =>
          ((ab (g i)).mp (gb i)).resolve_right (fun h => ga i (K.1.eq_of_same_members _ _ h))
        by_cases hit : ∃ i, f i = a
        · obtain_dep ⟨i,ia⟩ := hit
          classical
          let skip (q : W) : W := if s q = i then z₀ else s q
          have miss q : skip q ≠ i := by
            change (if s q = i then z₀ else s q) ≠ i
            by_cases h : s q = i
            · rw [ite_eq_left h]
              exact fun e => nz q (h.trans e.symm)
            · rw [ite_eq_right h]
              exact h
          have sel : Function.Injective skip := by
            intro p q e
            by_cases hp : s p = i <;> by_cases hq : s q = i
            · exact injective (hp.trans hq.symm)
            · exact (nz q (by simpa only [skip,hp,hq,ite_true,ite_false] using e.symm)).elim
            · exact (nz p (by simpa only [skip,hp,hq,ite_true,ite_false] using e)).elim
            · exact injective (by simpa only [skip,hp,hq,ite_false] using e)
          exact lower (f ∘ skip) (fi.comp sel) (fun q => fb (skip q))
            (fun q e => miss q (fi (e.trans ia.symm)))
        · exact lower f fi fb (fun q e => hit ⟨q,e⟩)
      · exact KP.mem_irrefl_d K b (hw.subset_limitOrdinal K lim b bw)
  obtain_dep ⟨g,gg⟩ := infinite
  have image (i : W) : ∃ j, ∃ y, M.mem y F ∧ Rd_entry_d i.val y g ∧ Rd_entry_d y j c := by
    obtain_dep ⟨y,yF,iy⟩ := gg.1.2.2 i.val i.property
    obtain_dep ⟨j,_,yj⟩ := count.1.2.2 y yF
    exact ⟨j,y,yF,iy,yj⟩
  obtain_dep ⟨f,hf⟩ := Classical.axiomOfChoice image
  have fi : Function.Injective f := by
    intro p q eq
    obtain_dep ⟨x,_,px,xp⟩ := hf p
    obtain_dep ⟨y,_,qy,yq⟩ := hf q
    have xy := count.2 x y (f q) (eq ▸ xp) yq
    exact Subtype.ext (gg.2 p.val q.val y (xy ▸ px) qy)
  intro n nw
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨b,nb,bw⟩ := hw.1.2 n nw
  apply no_bound b bw f fi
  intro i
  obtain_dep ⟨y,yF,_,yj⟩ := hf i
  have jw := count.1.output_mem_of_pairMember yj
  rcases ow.wellOrder.linear.compare (f i) jw n nw with eq | lt | gt
  · exact (nb _).mpr (.inr eq)
  · exact (nb _).mpr (.inl lt)
  · exact (fail ⟨y,f i,yF,yj,gt⟩).elim

/-- 在计数图中取指标更高的一项。它与禁用前缀相交的各个有界段能沿有限初段合并。 -/
theorem co_ad_available_l (K : M.Models KP) (wf : WellFounded M.mem) {ω F c : M.Domain}
    (hw : M.IsOmega ω) (fam : Co_ad_family0_d ω F)
    (fn : M.IsSetInjectionFromTo (kp_pair_l K) c F ω)
    (cofinal : ∀ n, M.mem n ω → ∃ v j, M.mem v F ∧ Rd_entry_d v j c ∧ M.mem n j) :
    ∀ n, M.mem n ω → ∃ m, M.mem m ω ∧ Co_ad_avoid0_d ω F c n m := by
  have ow := hw.isOrdinal K
  obtain_dep ⟨z,zero,zω⟩ := hw.1.1
  intro n nω
  obtain_dep ⟨v,j,vF,vj,nj⟩ := cofinal n nω
  have jw := fn.1.output_mem_of_pairMember vj
  obtain_dep ⟨s,sn,sw⟩ := hw.1.2 n nω
  have sj : M.MemberSubset s j := fun k ks => ((sn k).mp ks).elim
    ((ow.mem jw).transitive n nj k) (fun eq => (K.1.eq_of_same_members k n eq).symm ▸ nj)
  have bound (s : M.Domain) : M.mem s ω → M.MemberSubset s j →
      ∃ b, M.mem b ω ∧ ∀ y, M.mem y F → ∀ i, M.mem i s → Rd_entry_d y i c →
        ∀ m, M.mem m v → M.mem m y → M.mem m b := by
    induction s using wf.induction with
    | h s ih =>
      intro sω sj
      rcases (ow.mem sω).classify K.1 with empty | ⟨a,oa,sa⟩ | lim
      · exact ⟨z,zω,fun _ _ i is => (empty i is).elim⟩
      · have as' := sa.predecessor_mem
        have aw := ow.transitive s sω a as'
        have ae : M.MemberSubset a s := fun i ia => (sa i).mpr (.inl ia)
        obtain_dep ⟨b,bw,prior⟩ := ih a as' aw (fun i ia => sj i (ae i ia))
        by_cases hit : ∃ u, M.mem u F ∧ Rd_entry_d u a c
        · obtain_dep ⟨u,uF,ua⟩ := hit
          have ne : v ≠ u := fun eq =>
            KP.mem_irrefl_d K j ((fn.1.1.2 u a j ua (eq ▸ vj)) ▸ sj a as')
          obtain_dep ⟨d,dw,one⟩ := fam.2 v vF u uF ne
          obtain_dep ⟨e,ew,subb,subd⟩ : ∃ e, M.mem e ω ∧ M.MemberSubset b e ∧ M.MemberSubset d e := by
            rcases ow.wellOrder.linear.compare b bw d dw with eq | bd | db
            · exact ⟨d,dw,fun m hm => (eq m).mp hm,fun _ h => h⟩
            · exact ⟨d,dw,(ow.mem dw).transitive b bd,fun _ h => h⟩
            · exact ⟨b,bw,fun _ h => h,(ow.mem bw).transitive d db⟩
          refine ⟨e,ew,fun y yF i is yi m mv my => ?_⟩
          rcases (sa i).mp is with ia | eq
          · exact subb m (prior y yF i ia yi m mv my)
          · have ie := K.1.eq_of_same_members i a eq
            have yu := fn.2 y u a (ie ▸ yi) ua
            exact subd m (one m mv (yu ▸ my))
        · refine ⟨b,bw,fun y yF i is yi m mv my => ?_⟩
          rcases (sa i).mp is with ia | eq
          · exact prior y yF i ia yi m mv my
          · exact (hit ⟨y,yF,K.1.eq_of_same_members i a eq ▸ yi⟩).elim
      · exact (KP.mem_irrefl_d K s (hw.subset_limitOrdinal K lim s sω)).elim
  obtain_dep ⟨b,bw,bd⟩ := bound s sw sj
  obtain_dep ⟨k,kw,nk,bk⟩ : ∃ k, M.mem k ω ∧ (n = k ∨ M.mem n k) ∧ (b = k ∨ M.mem b k) := by
    rcases ow.wellOrder.linear.compare n nω b bw with eq | nb | bn
    · exact ⟨b,bw,.inl (K.1.eq_of_same_members n b eq),.inl rfl⟩
    · exact ⟨b,bw,.inr nb,.inl rfl⟩
    · exact ⟨n,nω,.inl rfl,.inr bn⟩
  obtain_dep ⟨m,mv,km⟩ := (fam.1 v vF).2 k kw
  have mw := (fam.1 v vF).1 m mv
  have extend x (h : x = k ∨ M.mem x k) : M.mem x m :=
    h.elim (fun e => e.symm ▸ km) ((ow.mem mw).transitive k km x)
  refine ⟨m,mw,extend n nk,fun y yF i _ yi ni my => ?_⟩
  have mb := bd y yF i ((sn i).mpr (ni.imp_right fun (e : i = n) => e ▸ fun _ => Iff.rfl)) yi m mv my
  exact KP.mem_irrefl_d K m ((ow.mem mw).transitive b (extend b bk) m mb)

/-- 对每个 n 取最小可用自然数。若 n<i，以 i 为界的最小选择已给出所有早期选择的共同上界。 -/
theorem co_ad_diagonal_l (K : M.Models KP) {ω F c : M.Domain} (hw : M.IsOmega ω)
    (schedule : Fn0_d F ω c)
    (available : ∀ n, M.mem n ω → ∃ m, M.mem m ω ∧ Co_ad_avoid0_d ω F c n m) :
    ∃ r, Co_ad_next0_d ω F r := by
  have ow := hw.isOrdinal K
  have least n (nw : M.mem n ω) : ∃ m, M.mem m ω ∧ Co_ad_avoid0_d ω F c n m ∧
      ∀ q, M.mem q m → ¬ Co_ad_avoid0_d ω F c n q := by
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ co_ad_avoid0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
      delta0 := deltaₛ co_ad_avoid0_delta_l .. }
    let ρ : Env M 4 := ⟨fun i => [ω,F,c,n].get i,fun _ => ω⟩
    obtain_dep ⟨A,a⟩ := KP.separation_exists_d K φ ρ ω
    have spec t : M.mem t A ↔ M.mem t ω ∧ Co_ad_avoid0_d ω F c n t :=
      (a t).trans (and_congr_right fun _ => readₛ co_ad_avoid0_sat_l K.1 ..)
    obtain_dep ⟨m,mw,hm⟩ := available n nw
    obtain_dep ⟨b,ba,min⟩ := ow.wellOrder.least A (fun x hx => ((spec x).mp hx).1) ⟨m,(spec m).mpr ⟨mw,hm⟩⟩
    obtain_dep ⟨bw,hb⟩ := (spec b).mp ba
    refine ⟨b,bw,hb,fun q qb hq => ?_⟩
    have qw := ow.transitive b bw q qb
    rcases min q ((spec q).mpr ⟨qw,hq⟩) with eq | bq
    · exact KP.mem_irrefl_d K b ((K.1.eq_of_same_members b q eq).symm ▸ qb)
    · exact KP.mem_irrefl_d K b (ow.wellOrder.linear.trans b bw q qw b bw bq qb)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ co_ad_diagonal0_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ co_ad_diagonal0_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [ω,F,c].get i,fun _ => ω⟩
  obtain_dep ⟨r,rs⟩ := KP.separation_exists_d K φ ρ ω
  have read m : M.mem m r ↔ M.mem m ω ∧ Co_ad_diagonal0_d ω F c m :=
    (rs m).trans (and_congr_right fun _ => readₛ co_ad_diagonal0_sat_l K.1 ..)
  refine ⟨r,fun x hx => ((read x).mp hx).1,?_,?_⟩
  · intro n nw
    obtain_dep ⟨m,mw,avail,min⟩ := least n nw
    exact ⟨m,(read m).mpr ⟨mw,n,nw,avail,min⟩,avail.1⟩
  · intro y yF
    obtain_dep ⟨i,iw,yi⟩ := schedule.2.1 y yF
    obtain_dep ⟨b,bw,avail,_⟩ := least i iw
    obtain_dep ⟨t,sb,tw⟩ := hw.1.2 b bw
    refine ⟨t,tw,fun m mr my => ?_⟩
    obtain_dep ⟨mw,n,nw,hn,hmin⟩ := (read m).mp mr
    have ni : M.mem n i := by
      rcases ow.wellOrder.linear.compare n nw i iw with eq | ni | inn
      · exact (hn.2 y yF i iw yi (.inr (K.1.eq_of_same_members n i eq).symm) my).elim
      · exact ni
      · exact (hn.2 y yF i iw yi (.inl inn) my).elim
    have nb : Co_ad_avoid0_d ω F c n b := by
      refine ⟨(ow.mem bw).transitive i avail.1 n ni,fun x xF k kw xk kn => ?_⟩
      exact avail.2 x xF k kw xk (.inl (kn.elim ((ow.mem iw).transitive n ni k) (fun e => e.symm ▸ ni)))
    rcases ow.wellOrder.linear.compare m mw b bw with eq | mb | bm
    · exact (sb m).mpr (.inr eq)
    · exact (sb m).mpr (.inl mb)
    · exact (hmin b bm nb).elim

/-- 对角选择实际发生在相对构造类内。前缀值域和其计数图作为同一相对类中的对象使用。 -/
theorem co_ad_diagonal_relative_l (K : M.Models KPi) (wf : WellFounded M.mem) {S ω F c : M.Domain}
    (tr : M.TransitiveSet S) (hw : M.IsOmega ω) (hF : La_d S F) (hc : La_d S c)
    (schedule : Fn0_d F ω c)
    (available : ∀ n, M.mem n ω → ∃ m, M.mem m ω ∧ Co_ad_avoid0_d ω F c n m) :
    ∃ r, La_d S r ∧ Co_ad_next0_d ω F r := by
  let E := la_model_l S K
  let kp := (KPi.models_iff_l.mp K).1
  let k := la_model_kp_l S K tr
  let H := la_model_kpi_wf_l S K tr wf
  let w : E.Domain := ⟨ω,la_ordinal_l S K tr (hw.isOrdinal kp)⟩
  let f : E.Domain := ⟨F,hF⟩
  let d : E.Domain := ⟨c,hc⟩
  obtain_dep ⟨w',hw',_⟩ := KPi.exists_omega_l H
  let ρ : Env E 1 := ⟨fun _ => w',fun _ => w'⟩
  have eq : w'.val = ω := (omega0_iff_l K hw).mp
    ((omega0_sat_l kp.1 (image_env_l (M := E) (N := M) Subtype.val ρ) .newest).mp
      ((la_model_delta_l S K tr (omega0_delta_l .newest) ρ).mp
        ((omega0_sat_l k.1 ρ .newest).mpr ((omega0_iff_l H hw').mpr rfl))))
  have ow : E.IsOmega w := (Subtype.ext eq : w' = w) ▸ hw'
  let η : Env E 3 := ⟨fun i => [f,w,d].get i,fun _ => w⟩
  have fn : Fn0_d f w d := (fn0_sat_l k.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    ((la_model_delta_l S K tr (fn0_delta_l ..) η).mpr
      ((fn0_sat_l kp.1 (image_env_l (M := E) (N := M) Subtype.val η) (.bound 0) (.bound 1) (.bound 2)).mpr schedule))
  obtain ⟨r,hr⟩ := co_ad_diagonal_l k ow fn (by
    intro n nw
    obtain_dep ⟨m,mw,hm⟩ := available n.val nw
    let m₀ : E.Domain := ⟨m,la_transitive_l S K tr w.property mw⟩
    let τ : Env E 5 := ⟨fun i => [w,f,d,n,m₀].get i,fun _ => w⟩
    exact ⟨m₀,mw,(co_ad_avoid0_sat_l k.1 τ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((la_model_delta_l S K tr (co_ad_avoid0_delta_l ..) τ).mpr
        ((co_ad_avoid0_sat_l kp.1 (image_env_l (M := E) (N := M) Subtype.val τ)
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr hm))⟩)
  let τ : Env E 3 := ⟨fun i => [w,f,r].get i,fun _ => w⟩
  exact ⟨r.val,r.property,(co_ad_next0_sat_l (image_env_l (M := E) (N := M) Subtype.val τ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((la_model_delta_l S K tr (co_ad_next0_delta_l ..) τ).mp ((co_ad_next0_sat_l τ (.bound 0) (.bound 1) (.bound 2)).mpr hr))⟩

/-- 原 Hartogs 参数条款给出前缀长度的构造计数图。把它沿前缀单射推到实际值域，
    在同一相对类中得到所需的计数，同时保留最初 ω 项给出的无限性。 -/
theorem co_ad_count_prefix_l (K : M.Models KPi) {S ω κ α Z : M.Domain}
    (tr : M.TransitiveSet S) (hw : M.IsOmega ω) (cut : Co_constructible_omega_d (KPi.models_iff_l.mp K).1 S ω κ)
    (hα : M.mem α κ) (wα : M.MemberSubset ω α) (hZ : La_d S Z)
    (seq : M.IsSequenceOfLength (kp_pair_l (KPi.models_iff_l.mp K).1) Z α)
    (dis : ∀ i j y, Rd_entry_d i y Z → Rd_entry_d j y Z → i = j) :
    ∃ F c, M.IsRangeOf (kp_pair_l (KPi.models_iff_l.mp K).1) F Z ∧ La_d S F ∧ La_d S c ∧
      M.IsSetInjectionFromTo (kp_pair_l (KPi.models_iff_l.mp K).1) c F ω ∧
      M.CardinalLessOrEqual (kp_pair_l (KPi.models_iff_l.mp K).1) ω F := by
  let kp := (KPi.models_iff_l.mp K).1
  let I := kp_pair_l kp
  obtain_dep ⟨g,hg,inj⟩ := (cut.2 α seq.1).mp hα
  obtain_dep ⟨F,rF⟩ := rd_fun_exists_l kp .range Z Z Z
  have hF := la_closed_l S K .range hZ hZ hZ rF
  have rang : M.IsRangeOf I F Z := rF
  have hω := la_ordinal_l S K tr (hw.isOrdinal kp)
  have hA := la_ordinal_l S K tr seq.1
  obtain_dep ⟨P,pr⟩ := rd_fun_exists_l kp .prod F ω F
  have hP := la_closed_l S K .prod hF hω hF pr
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 5) <|
      .conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
        (.conj (rd_entry0_m .newest (.bound 2) (.bound 7)) (rd_entry0_m .newest (.bound 1) (.bound 8)))
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 5 := ⟨fun i => [F,ω,α,Z,g].get i,fun _ => F⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ y, M.mem y F ∧ ∃ j, M.mem j ω ∧ ∃ i, M.mem i α ∧
      KPair_d M p y j ∧ Rd_entry_d i y Z ∧ Rd_entry_d i j g := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l kp.1,rd_entry0_sat_l kp.1]
    rfl
  have pars : ∀ i, La_d S (ρ.bound i) :=
    Fin.cases hF (Fin.cases hω (Fin.cases hA (Fin.cases hZ (Fin.cases hg (fun i => Fin.elim0 i)))))
  obtain_dep ⟨c,hc,cs⟩ := la_separation_l S K tr φ ρ pars hP
  have typed p (pc : M.mem p c) := (sat p).mp ((cs p).mp pc).2
  have entry y j : Rd_entry_d y j c ↔ M.mem y F ∧ M.mem j ω ∧ ∃ i, M.mem i α ∧ Rd_entry_d i y Z ∧ Rd_entry_d i j g := by
    constructor
    · rintro ⟨p,tag,pc⟩
      obtain_dep ⟨v,hv,k,hk,i,hi,tag',iv,ik⟩ := typed p pc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' tag
      exact_pack ⟨hv,hk,i,hi,iv,ik⟩
    · rintro ⟨yF,jw,i,ia,iy,ij⟩
      obtain_dep ⟨p,tag⟩ := I.total y j
      exact ⟨p,tag,(cs p).mpr ⟨(pr p).mpr ⟨y,j,yF,jw,tag⟩,(sat p).mpr ⟨y,yF,j,jw,i,ia,tag,iy,ij⟩⟩⟩
  have total y (yF : M.mem y F) : ∃ j, M.mem j ω ∧ Rd_entry_d y j c := by
    obtain_dep ⟨i,iy⟩ := (rang y).mp yF
    have ia := (seq.2.2 i).mpr ⟨y,iy⟩
    obtain_dep ⟨j,jw,ij⟩ := inj.1.2.2 i ia
    exact ⟨j,jw,(entry y j).mpr ⟨yF,jw,i,ia,iy,ij⟩⟩
  have cf : M.IsSetFunctionFromTo I c F ω := by
    refine ⟨⟨fun p pc => ?_,fun y j k yj yk => ?_⟩,
      fun y => ⟨fun yF => (total y yF).imp (fun _ h => h.2),fun ⟨j,jy⟩ => ((entry y j).mp jy).1⟩,total⟩
    · obtain_dep ⟨y,_,j,_,_,_,tag,_,_⟩ := typed p pc
      exact ⟨y,j,tag⟩
    · obtain_dep ⟨_,_,i,_,iy,ij⟩ := (entry y j).mp yj
      obtain_dep ⟨_,_,i',_,iy',ik⟩ := (entry y k).mp yk
      exact inj.1.1.2 i j k ij ((dis i i' y iy iy').symm ▸ ik)
  have cz : M.IsSetInjectionFromTo I c F ω := ⟨cf,fun u v j uj vj => by
    obtain_dep ⟨_,_,i,_,iu,ij⟩ := (entry u j).mp uj
    obtain_dep ⟨_,_,k,_,kv,kj⟩ := (entry v j).mp vj
    exact seq.2.1.2 i u v iu ((inj.2 i k j ij kj).symm ▸ kv)⟩
  have full : Fn0_d α F Z := fn0_of_function_l kp ⟨seq.2.1,seq.2.2,fun i ia => by
    obtain_dep ⟨y,iy⟩ := (seq.2.2 i).mp ia
    exact ⟨y,(rang y).mpr ⟨i,iy⟩,iy⟩⟩
  obtain_dep ⟨B,hs⟩ := res0_exists_l kp Z ω F
  have restr := res0_restriction_l kp full hs
  have ff : Fn0_d ω F B := ⟨hs.2.1,fun i iw => by
    obtain_dep ⟨y,yF,iy⟩ := full.2.1 i (wα i iw)
    exact ⟨y,yF,(restr.2 i y).mpr ⟨iw,iy⟩⟩,
    fun i _ y _ v _ iy iv => seq.2.1.2 i y v ((restr.2 i y).mp iy).2 ((restr.2 i v).mp iv).2⟩
  exact_pack ⟨F,c,rang,hF,hc,cz,B,fn0_function_l kp ff,fun i j y iy jy =>
    dis i j y ((restr.2 i y).mp iy).2 ((restr.2 j y).mp jy).2⟩

/-- 把可数前缀的实际对角候选接到相对良序的最小选择，并在相对类内部重读同一证书。 -/
theorem co_ad_pick_countable_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {ω κ a x S F c : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ) (seed : Co_parameter_seed0_d κ a x S)
    (hF : La_d S F) (hc : La_d S c) (fam : Co_ad_family0_d ω F)
    (fn : M.IsSetInjectionFromTo (kp_pair_l (KPi.models_iff_l.mp K).1) c F ω)
    (infinite : M.CardinalLessOrEqual (kp_pair_l (KPi.models_iff_l.mp K).1) ω F) :
    let E := la_model_l S K
    let w : E.Domain := ⟨ω,la_ordinal_l S K (co_parameter_seed_transitive_l ord aκ xκ seed)
      (hw.isOrdinal (KPi.models_iff_l.mp K).1)⟩
    let f : E.Domain := ⟨F,hF⟩
    ∃ R s r, Co_seed_order0_d κ a x S R ∧ KPair_d M s S R ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r ∧
      ∃ a b : E.Domain, a.val = s ∧ b.val = r ∧
        Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l w f) ⟨S,la_seed_l S K⟩ a b := by
  dsimp only
  let kp := (KPi.models_iff_l.mp K).1
  have tr := co_parameter_seed_transitive_l ord aκ xκ seed
  obtain_dep ⟨v,hv,next⟩ := co_ad_diagonal_relative_l K wf tr hw hF hc (fn0_of_function_l kp fn.1)
    (co_ad_available_l kp wf hw fam fn (co_ad_count_cofinal_l kp wf hw fn infinite))
  obtain_dep ⟨R,s,r,rel,pair,least⟩ := co_ad_pick_l K wf sep ord aκ xκ seed ⟨v,hv,next⟩
  obtain_dep ⟨O,t,_,lt,ord',pair'⟩ := co_seed_order_in_la_l K ord aκ xκ seed
  have eq := co_seed_order_unique_l kp.1 ord' rel
  have e := (kp_pair_l kp).unique (eq ▸ pair') pair
  let E := la_model_l S K
  let s₀ : E.Domain := ⟨s,e ▸ lt⟩
  let w : E.Domain := ⟨ω,la_ordinal_l S K tr (hw.isOrdinal kp)⟩
  let f : E.Domain := ⟨F,hF⟩
  have env : image_env_l (M := E) (N := M) Subtype.val (co_ad_env_l w f) = co_ad_env_l ω F :=
    Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  have h : Ja_order_least_d co_ad_next_s.toUnarySchema
      (image_env_l (M := E) (N := M) Subtype.val (co_ad_env_l w f)) S s₀.val r := env.symm ▸ least
  obtain_dep ⟨r₀,er,hr⟩ := ja_order_least_in_la_l K wf tr co_ad_next_s (co_ad_env_l w f) s₀ h
  exact_pack ⟨R,s,r,rel,pair,least,s₀,r₀,rfl,er,hr⟩

/-- 给定已经落在相对构造类的原前缀，从参数条款直接完成下一项，无需另给前缀计数图。 -/
theorem co_ad_pick_prefix_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {ω κ a x S α Z : M.Domain} (hw : M.IsOmega ω)
    (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ) (seed : Co_parameter_seed0_d κ a x S)
    (cut : Co_constructible_omega_d (KPi.models_iff_l.mp K).1 S ω κ)
    (hα : M.mem α κ) (wα : M.MemberSubset ω α) (hZ : La_d S Z)
    (seq : M.IsSequenceOfLength (kp_pair_l (KPi.models_iff_l.mp K).1) Z α)
    (dis : ∀ i j y, Rd_entry_d i y Z → Rd_entry_d j y Z → i = j)
    (fam : ∀ F, M.IsRangeOf (kp_pair_l (KPi.models_iff_l.mp K).1) F Z → Co_ad_family0_d ω F) :
    ∃ F R s r, M.IsRangeOf (kp_pair_l (KPi.models_iff_l.mp K).1) F Z ∧
      Co_seed_order0_d κ a x S R ∧ KPair_d M s S R ∧ La_d S r ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r := by
  have tr := co_parameter_seed_transitive_l cut.1 aκ xκ seed
  obtain_dep ⟨F,c,rF,hF,hc,fn,inf⟩ := co_ad_count_prefix_l K tr hw cut hα wα hZ seq dis
  obtain_dep ⟨R,s,r,order,tag,least,s₀,r₀,es,er,_⟩ :=
    co_ad_pick_countable_l K wf sep hw cut.1 aκ xκ seed hF hc (fam F rF) fn inf
  exact_pack ⟨F,R,s,r,rF,order,tag,er ▸ r₀.property,least⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AlmostDisjointDiagonal
