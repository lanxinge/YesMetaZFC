import YesMetaZFC.Model.Forcing.Names.BairePredicate
import YesMetaZFC.Model.Forcing.Embedding.Rank
open scoped YesMetaZFC.Tactic.Slim

/-! # 返回映射下的泛 Baire 名字

从泛型像生成滤子时，只需命中原模型给出的稠密集。
在目标中逐段检验前缀，无须把该滤子延拓为目标的泛型。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Descriptive
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {V : Structure.{w}}

section
variable (hZF : M.Models ZF) {P R τ s p : M.Domain} (O : Cond_order_d M P R P)
include hZF O

theoremₛ Ap_tag_d.lower_l (name : Name_d M P τ) (hp : M.mem p P)
    (tag : Ap_tag_d P R τ p s) {q} (hq : M.mem q P) (qp : Entry_d M q p R) :
    Ap_tag_d P R τ q s := by
  obtain ⟨b,hb,pb,t,ct,force⟩ := tag
  have tn := check_name_l M (check_range_l M hZF) hb ct
  have reg := forces_closed_regular_l O hZF ap_prefix_m ap_prefix_closed_l (ap_env_l t τ)
    (Fin.cases tn (Fin.cases name (fun i => Fin.elim0 i)))
  exact ⟨b,hb,O.trans q p b hq hp hb qp pb,t,ct,
    reg.1 p q hp ⟨hq,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hq),qp⟩ force⟩

theoremₛ ap_tag_value_l {G} (g : Generic_d M P R P G)
    {x y : (extension_l M hZF P R P G).Domain}
    (ground : Gval_d M P R P G s x) (value : Qval_d M P R P G τ y) :
    (∃ p, G p ∧ Ap_tag_d P R τ p s) ↔ (extension_l M hZF P R P G).MemberSubset x y := by
  let E := extension_l M hZF P R P G
  have atBase {b t} (gb : G b) (ct : Check_d M b s t) :
      (∃ p, G p ∧ Forces_d M P R P ap_prefix_m (ap_env_l t τ) p) ↔ E.MemberSubset x y := by
    obtain ⟨k,ck,_⟩ := check_map_l O hZF g gb
    have tv : Qval_d M P R P G t x :=
      (gval_check_map_l O hZF g gb k ck s x).mp ground ▸ ck s t ct
    have val : Env_val_d hZF (ap_env_l t τ) (ap_env_l (M := E) x y) := by
      intro a
      cases a with
      | free _ => exact value
      | bound i => exact Fin.cases tv (Fin.cases value (fun j => Fin.elim0 j)) i
    exact (forcing_truth_l O hZF g ap_prefix_m ap_prefix_closed_l _ _ val).trans
      (Formula.satisfies_subset_iff (ap_env_l (M := E) x y) (.bound 0) (.bound 1))
  constructor
  · rintro ⟨p,gp,b,hb,pb,t,ct,force⟩
    exact (atBase (g.upward p b gp hb pb) ct).mp ⟨p,gp,force⟩
  · intro sub
    obtain ⟨b,t,gb,ct,_⟩ := ground
    obtain ⟨p,gp,force⟩ := (atBase gb ct).mpr sub
    obtain ⟨q,gq,qp,qb⟩ := g.directed p b gp gb
    have reg := forces_closed_regular_l O hZF ap_prefix_m ap_prefix_closed_l (ap_env_l t τ)
      (Fin.cases (check_name_l M (check_range_l M hZF) (g.proper b gb).1 ct)
        (Fin.cases (qval_name_l value) (fun i => Fin.elim0 i)))
    exact ⟨q,gq,b,(g.proper b gb).1,qb,t,ct,
      reg.1 p q (g.proper p gp).1 ⟨(g.proper q gq).1,(g.proper q gq).2,qp⟩ force⟩

end

/-- 成员满的初等嵌入上，实际条件及稠密集的成员都有旧原像。 -/
theoremₛ generic_restrict_full_l (hM : Extensional M) (hN : Extensional N)
    (j : M.Domain → N.Domain) (elem : Pe_d j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {P R : M.Domain} {G} (g : Generic_d N (j P) (j R) (j P) G) :
    Generic_d M P R P (fun p => G (j p)) := by
  have pull b (hb : G b) := (full P b).mp (g.proper b hb).1
  refine ⟨fun p hp => ⟨(em_member_l j elem p P).mpr (g.proper (j p) hp).1,
      fun eq => (g.proper (j p) hp).2 (congrArg j eq)⟩,?_,?_,?_,?_⟩
  · obtain ⟨b,hb⟩ := g.inhabited
    obtain ⟨p,_,rfl⟩ := pull b hb
    exact ⟨p,hb⟩
  · exact fun p q hp hq pq => g.upward (j p) (j q) hp ((em_member_l j elem q P).mp hq)
      ((em_entry_l hM hN j elem p q R).mp pq)
  · intro p q hp hq
    obtain ⟨b,hb,bp,bq⟩ := g.directed (j p) (j q) hp hq
    obtain ⟨a,_,rfl⟩ := pull b hb
    exact ⟨a,hb,(em_entry_l hM hN j elem a p R).mpr bp,(em_entry_l hM hN j elem a q R).mpr bq⟩
  · intro p hp D dense
    have d : Dense_d N (j P) (j R) (j P) (fun b => N.mem b (j D)) (j p) := by
      intro b below
      obtain ⟨a,_,rfl⟩ := (full P b).mp below.1
      obtain ⟨q,qa,qd⟩ := dense a ((em_below_l hM hN j elem P R P a p).mpr below)
      exact ⟨j q,(em_below_l hM hN j elem P R P q a).mp qa,(em_member_l j elem q D).mp qd⟩
    obtain ⟨b,hb,bd⟩ := g.meets (j p) hp (j D) d
    obtain ⟨a,_,rfl⟩ := pull b hb
    exact ⟨a,hb,(em_member_l j elem a D).mpr bd⟩

set_predicate Ap_out_d / ap_out_m (ω A P R τ p) in M :=
  ⟪∃ C, (∀ x ∈ C, x ∉ A) ∧ Ap_side_d(ω, C, P, R, τ, p)⟫

set_predicate Ap_decide_d / ap_decide_m (ω A P R) in M :=
  ⟪∀ τ, ∀ p ∈ P, ∃ q ∈ P, Rd_entry_d(q, p, R) ∧
    (Ap_side_d(ω, A, P, R, τ, q) ∨ Ap_out_d(ω, A, P, R, τ, q))⟫

theoremₛ ap_decide_l (hZF : M.Models ZF) {ω B σ A P R}
    (top : Ds_baire_top_d (kp_pair_l (ZF.modelsKP hZF)) ω B σ)
    (ub : Ub_top_d hZF ω B σ A) (O : Cond_order_d M P R P) : Ap_decide_d ω A P R := by
  intro τ p hp
  obtain ⟨L,lab⟩ := ap_label_l hZF ub.baire.1 P R τ
  letₛ C := ⟪x ∈ B | x ∉ A⟫
  obtain ⟨q,hq,qp,side⟩ := ub.decide_l hZF (L := L) top hC O.refl p hp
  exact ⟨q,hq,qp,side.imp (fun pos => ⟨L,lab,pos⟩)
    (fun neg => ⟨C,fun x hx => ((hC x).mp hx).2,L,lab,neg⟩)⟩

/-- 只判定实数名族内实际出现的条目，而且只需在该条目的条件以下稠密。 -/
set_predicate Ap_ready_d / ap_ready_m (ω A P R r) in M :=
  ⟪∀ τ p, entry_sat_l(τ,p,r) → ∀ b ∈ P, Rd_entry_d(b,p,R) → ∃ q ∈ P, Rd_entry_d(q,b,R) ∧
    (Ap_side_d(ω,A,P,R,τ,q) ∨ Ap_out_d(ω,A,P,R,τ,q))⟫

theoremₛ Ap_decide_d.ready_l {ω A P R r : M.Domain} (h : Ap_decide_d ω A P R) :
    Ap_ready_d ω A P R r := fun τ _ _ b hb _ => h τ b hb

/-- 返回图固定全部自然数和有限列。K 是泛型像的上闭包，
不要求它遇到目标模型中任意新增的稠密集。 -/
structure Ap_return_d (e : M.Domain → V.Domain) (ω P R : M.Domain)
    (G : M.Domain → Prop) (K : V.Domain) : Prop where
  elem : Pe_d e
  order : Cond_order_d M P R P
  generic : Generic_d M P R P G
  numbers : ∀ n, V.mem n (e ω) → ∃ i, M.mem i ω ∧ e i = n
  finite : ∀ n s, M.mem n ω → Fn0_d (e n) (e ω) s → ∃ t, Fn0_d n ω t ∧ e t = s
  generated : ∀ q, V.mem q K ↔ V.mem q (e P) ∧ ∃ p, G p ∧ Entry_d V (e p) q (e R)

section
variable (hM : M.Models ZF) (hV : V.Models ZF)
  {e : M.Domain → V.Domain} {ω P R A τ p r α : M.Domain} {G : M.Domain → Prop}
  {K x : V.Domain} (ret : Ap_return_d e ω P R G K)
include hM hV ret

theoremₛ Ap_return_d.mem_l (gp : G p) : V.mem (e p) K := by
  have hp := (em_member_l e ret.elem p P).mp (ret.generic.proper p gp).1
  exact (ret.generated _).mpr ⟨hp,p,gp,(em_order_l hM.1 hV.1 e ret.elem ret.order).refl _ hp⟩

theoremₛ Ap_return_d.filter_l : Ul_filter_d (e P) (e R) K := by
  have O := em_order_l hM.1 hV.1 e ret.elem ret.order
  have sub q h := ((ret.generated q).mp h).1
  have g := ret.generic
  obtain ⟨p,hp⟩ := g.inhabited
  refine ⟨sub,⟨e p,ret.mem_l hM hV hp,id⟩,?_,?_⟩
  · intro a ha b hb ab
    obtain ⟨aP,s,hs,sa⟩ := (ret.generated a).mp ha
    exact (ret.generated b).mpr ⟨hb,s,hs,O.trans _ a b (sub _ (ret.mem_l hM hV hs)) aP hb sa ab⟩
  · intro a ha b hb
    obtain ⟨aP,s,hs,sa⟩ := (ret.generated a).mp ha
    obtain ⟨bP,t,ht,tb⟩ := (ret.generated b).mp hb
    obtain ⟨u,hu,us,ut⟩ := g.directed s t hs ht
    have up := ret.mem_l hM hV hu
    have le s hs us a ha sa := O.trans (e u) (e s) a (sub _ up) (sub _ (ret.mem_l hM hV hs))
      ha ((em_entry_l hM.1 hV.1 e ret.elem u s R).mp us) sa
    exact ⟨_,up,le s hs us a aP sa,le t ht ut b bP tb⟩

theoremₛ Ap_return_d.meets_l {D} (dense : Ul_dense_d ω P R D) :
    Ul_meets_d (e ω) K (e D) := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := ret.numbers n hn
  letₛ W := ⟪q ∈ P | Rd_entry_d(i, q, D)⟫
  obtain ⟨p,hp⟩ := ret.generic.inhabited
  obtain ⟨q,hq,hw⟩ := ret.generic.meets p hp W (by
    intro s hs
    obtain ⟨a,ha,as',ia⟩ := dense i hi s hs.1
    exact ⟨a,⟨ha,fun eq => KP.mem_irrefl_d (ZF.modelsKP hM) P (eq ▸ ha),as'⟩,(hW a).mpr ⟨ha,ia⟩⟩)
  exact ⟨_,ret.mem_l hM hV hq,(em_entry_l hM.1 hV.1 e ret.elem i q D).mp ((hW q).mp hw).2⟩

theoremₛ Ap_return_d.side_l (nt : Name_d M P τ) (gp : G p) (real : Fn0_d (e ω) (e ω) x)
    (read : ∀ n s, M.mem n ω → Fn0_d n ω s →
      (V.MemberSubset (e s) x ↔ ∃ q, G q ∧ Ap_tag_d P R τ q s))
    (side : Ap_side_d ω A P R τ p) : V.mem x (e A) := by
  obtain ⟨L,lab,D,dense,correct⟩ := side
  have win : Ul_safe_d (e ω) (e A) (e P) (e R) (e L) (e p) (e D) := by
    transferₛ from correct via ret.elem using [hM.1,hV.1] reading ul_safe_sat_l
  apply win K (ret.filter_l hM hV) (ret.mem_l hM hV gp) (ret.meets_l hM hV dense) x real
  have label : Ap_label_d (e ω) (e P) (e R) (e τ) (e L) := by
    transferₛ from lab via ret.elem using [hM.1,hV.1] reading ap_label_sat_l
  intro n hn s fs
  obtain ⟨i,hi,rfl⟩ := ret.numbers n hn
  obtain ⟨t,ft,rfl⟩ := ret.finite i s hi fs
  refine (read i t hi ft).trans ?_
  constructor
  · rintro ⟨q,gq,tag⟩
    exact ⟨e q,ret.mem_l hM hV gq,(em_entry_l hM.1 hV.1 e ret.elem q t L).mp
      ((lab q (ret.generic.proper q gq).1 i hi t ft).mpr tag)⟩
  · rintro ⟨q,hq,qt⟩
    obtain ⟨qP,b,gb,bq⟩ := (ret.generated q).mp hq
    have tag := (label q qP (e i) hn (e t) fs).mp qt
    have below := tag.lower_l hV (em_order_l hM.1 hV.1 e ret.elem ret.order)
      ((em_name_l hM.1 hV.1 e ret.elem).mp nt) qP
      ((em_member_l e ret.elem b P).mp (ret.generic.proper b gb).1) bq
    refine ⟨b,gb,?_⟩
    transferₛ from below via ret.elem using [hM.1,hV.1] reading ap_tag_sat_l

end

section
variable (hM : M.Models ZF) (hV : V.Models ZF)
  {e : M.Domain → V.Domain} {ω P R A τ p r α : M.Domain} {G : M.Domain → Prop}
  {K x : V.Domain} (ret : Ap_return_d e ω P R G K)
include hM hV ret

/-- 正侧条件恰好刻画返回后的谓词成员性。反向用原泛型遇到判定集，
不能仅由真实点落在某个开集推出它已满足一切稠密要求。 -/
theoremₛ Ap_return_d.entry_l (decide : Ap_ready_d ω A P R r)
    (name : Ap_name_d ω A P R r α) (nr : Name_d M P r)
    (gp : G p) (entry : Entry_d M τ p r) (real : Fn0_d (e ω) (e ω) x)
    (read : ∀ n s, M.mem n ω → Fn0_d n ω s →
      (V.MemberSubset (e s) x ↔ ∃ q, G q ∧ Ap_tag_d P R τ q s)) :
    (∃ q, G q ∧ Entry_d M τ q α) ↔ V.mem x (e A) := by
  have nt := (name_entry_l M nr entry).1
  constructor
  · rintro ⟨q,gq,qa⟩
    exact ret.side_l hM hV nt gq real read ((name.2 τ q).mp qa).2.2.2
  intro ha
  letₛ D := ⟪q ∈ P | Rd_entry_d(q, p, R) ∧ (Ap_side_d(ω, A, P, R, τ, q) ∨ Ap_out_d(ω, A, P, R, τ, q))⟫
  obtain ⟨q,gq,hd⟩ := ret.generic.meets p gp D (by
    intro b hb
    obtain ⟨a,hp,ab,side⟩ := decide τ p entry b hb.1 hb.2.2
    exact ⟨a,⟨hp,fun eq => KP.mem_irrefl_d (ZF.modelsKP hM) P (eq ▸ hp),ab⟩,(hD a).mpr
      ⟨hp,ret.order.trans a b p hp hb.1 (ret.generic.proper p gp).1 ab hb.2.2,side⟩⟩)
  obtain ⟨hp,qp,pos | ⟨C,disj,neg⟩⟩ := (hD q).mp hd
  · have ne : ¬ ∀ a, ¬ M.mem a A := by
      intro empty
      have empty' : ∀ z, ¬ V.mem z (e A) := by
        transferₛ from empty via ret.elem reading Formula.satisfies_isEmpty_iff
      exact empty' x ha
    exact ⟨q,gq,(name.2 τ q).mpr ⟨hp,⟨p,entry,qp⟩,ne,pos⟩⟩
  · have yes := ret.side_l hM hV nt gq real read neg
    let ρ := envₛ[C,A]
    let φ := set! (C A) ⟪∀ y ∈ C, y ∉ A⟫
    have fc : φ.FreeClosed := by closedₛ
    have moved := ret.elem φ fc ρ
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff] at moved
    exact (moved.mp disj x yes ha).elim

/-- 在逐点固定的后继模型中解释两个名字。只比较实际实数的有限前缀，
无需把新增的实数或泛型当作初等映射定义域中的元素。 -/
theoremₛ Ap_return_d.value_l (hN : N.Models ZF)
    (j : M.Domain → N.Domain) (elem : Pe_d j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)
    {H : N.Domain → Prop} (gen : Generic_d N (j P) (j R) (j P) H)
    (pull : ∀ p, G p ↔ H (j p))
    (decide : Ap_ready_d ω A P R r)
    (name : Ap_name_d ω A P R r α) (nr : Name_d M P r)
    {Z W y : (extension_l N hN (j P) (j R) (j P) H).Domain}
    (base : Qval_d N (j P) (j R) (j P) H (j r) Z)
    (value : Qval_d N (j P) (j R) (j P) H (j α) W)
    (hy : (extension_l N hN (j P) (j R) (j P) H).mem y Z)
    (real : Fn0_d (e ω) (e ω) x)
    (pre : ∀ n s, M.mem n ω → Fn0_d n ω s →
      ∃ t, Gval_d N (j P) (j R) (j P) H (j s) t ∧
        (V.MemberSubset (e s) x ↔ (extension_l N hN (j P) (j R) (j P) H).MemberSubset t y)) :
    (extension_l N hN (j P) (j R) (j P) H).mem y W ↔ V.mem x (e A) := by
  let E := extension_l N hN (j P) (j R) (j P) H
  have O := em_order_l hM.1 hN.1 j elem ret.order
  have graph {t} (nt : Name_d M P t) : ∀ v, M.mem v t → ∃ a b, KPair_d M v a b := by
    intro v hv
    balance via [(name_unfold_l M (name_ops_l M hM) P t).mp nt v hv]
  have read {τ} (yv : Qval_d N (j P) (j R) (j P) H (j τ) y)
      (n s) (hn : M.mem n ω) (fs : Fn0_d n ω s) :
      V.MemberSubset (e s) x ↔ ∃ q, G q ∧ Ap_tag_d P R τ q s := by
    obtain ⟨t,old,eq⟩ := pre n s hn fs
    refine eq.trans ((ap_tag_value_l hN O gen old yv).symm.trans ⟨?_,?_⟩)
    · rintro ⟨b,hb,tag⟩
      obtain ⟨p,_,rfl⟩ := (full P b).mp (gen.proper b hb).1
      refine ⟨p,(pull p).mpr hb,?_⟩
      transferₛ from tag via elem using [hM.1,hN.1] reading ap_tag_sat_l
    · rintro ⟨p,hp,tag⟩
      refine ⟨j p,(pull p).mp hp,?_⟩
      transferₛ from tag via elem using [hM.1,hN.1] reading ap_tag_sat_l
  constructor
  · intro h
    obtain ⟨u,b,ub,hb,yv⟩ := (qval_mem_l O hN gen value).mp h
    obtain ⟨τ,p,entry,rfl,rfl⟩ := (image_entries_l j full (graph name.1) u b).mp ub
    exact ret.side_l hM hV (name_entry_l M name.1 entry).1 ((pull p).mpr hb) real (read yv)
      ((name.2 τ p).mp entry).2.2.2
  · intro h
    obtain ⟨u,b,ub,hb,yv⟩ := (qval_mem_l O hN gen base).mp hy
    obtain ⟨τ,p,entry,rfl,rfl⟩ := (image_entries_l j full (graph nr) u b).mp ub
    obtain ⟨q,gq,tq⟩ := (ret.entry_l hM hV decide name nr ((pull p).mpr hb) entry real (read yv)).mpr h
    exact (qval_mem_l O hN gen value).mpr ⟨j τ,j q,(em_entry_l hM.1 hN.1 j elem τ q α).mp tq,
      (pull q).mp gq,yv⟩

end

end YesMetaZFC.Model.Forcing.Internal
