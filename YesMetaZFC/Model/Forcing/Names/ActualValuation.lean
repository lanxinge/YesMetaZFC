import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Collapse.RelationMap
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际接受集上的名字递归 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

structure Nv_edges_d (H S R : M.Domain) : Prop where
  pairs : ∀ p, M.mem p R → ∃ s t, KPair_d M p s t
  read : ∀ s t, Rd_entry_d s t R ↔ M.mem s S ∧ M.mem t S ∧ ∃ b, M.mem b H ∧ Entry_d M s b t

private set_predicate nv_edges_native_d / nv_edges_m (H S R) in M using (Extensional M) satisfies nv_edges_native_sat_l :=
  ⟪(∀ p ∈ R, ∃ s t, kpair0_sat_l(p, s, t)) ∧
    ∀ s t, rd_entry0_sat_l(s, t, R) ↔ s ∈ S ∧ t ∈ S ∧ ∃ b ∈ H, entry_sat_l(s, b, t)⟫

private theorem nv_edges_sat_l (hE : Extensional M) {n} (ρ : Env M n) (H S R : Term n) :
    Formula.satisfies ρ (nv_edges_m H S R) ↔ Nv_edges_d (H.eval ρ) (S.eval ρ) (R.eval ρ) := by
  rw [nv_edges_native_sat_l (M := M) hE]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.pairs,h.read⟩⟩

/-- 实际接受集上的递归取值是单一一阶公式，可以沿塔的完整 Łoś 运输。 -/
set_predicate Nv_value_d / nv_value_m (H S τ x) in M using (Extensional M) :=
  ⟪τ ∈ S ∧ ∃ R B F, nv_edges_sat_l(H, S, R) ∧ wc_map_sat_l(S, R, B, F) ∧ rd_entry0_sat_l(τ, x, F)⟫

private theorem nv_wf_l (z : M.Models ZF) {H S R : M.Domain} (edges : Nv_edges_d (M := M) H S R) :
    Wf_rel_d S R := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  intro Y _ h
  obtain_dep ⟨t,ht⟩ := h
  obtain_dep ⟨b,V,rV,tV⟩ := ZF.v_cover_l I z t
  let ρ : Env M 1 := ⟨fun _ => Y,fun _ => S⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj (v_m kpair_convention_l (.bound 1) .newest)
    (Formula.existsMem (.bound 2) (.mem .newest (.bound 1)))) }
  have test a : φ.denote ρ a ↔ ∃ V, V_d I a V ∧ ∃ x, M.mem x Y ∧ M.mem x V := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      v_sat_l I z.1,Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨a,_,ha,min⟩ := ZF.ordinal_min_l z φ ρ (v_ordinal_l I rV) ((test b).mpr ⟨V,rV,t,ht,tV⟩)
  obtain_dep ⟨V,rV,t,ht,tV⟩ := (test a).mp ha
  obtain_dep ⟨b,W,hba,rW,tW⟩ := (ZF.v_unfold_l I z rV t).mp tV
  refine ⟨t,ht,fun s hs st => ?_⟩
  obtain_dep ⟨_,_,_,_,p,pair,pt⟩ := (edges.read s t).mp st
  obtain_dep ⟨a₀,_,ha₀,_,hp⟩ := pair
  have pa := (hp a₀).mpr (Or.inl rfl)
  have sW := v_transitive_l I rW a₀ (v_transitive_l I rW p (tW p pt) a₀ pa) s ((ha₀ s).mpr rfl)
  exact min b hba ((test b).mpr ⟨W,rW,s,hs,sW⟩)

/-- 实际 H 上的名字取值是接受边的规范递归。H 即使仅对原地面泛型，
    包含名字支撑和 H 的 ZF 模型也能构造整张图。 -/
theorem nv_eval_exists_l (z : M.Models ZF) (H S : M.Domain) :
    ∃ R X F, Nv_edges_d (M := M) H S R ∧ Wc_map_d S R X F := by
  let I := kp_pair_l (ZF.modelsKP z)
  let ρ : Env M 1 := ⟨fun _ => H,fun _ => S⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 1)) }
  obtain_dep ⟨R,rel,hr⟩ := ZF.exists_setRelationOn_of_denote z I φ ρ S
  have edges : Nv_edges_d (M := M) H S R := ⟨rel.1,fun s t => (hr s t).trans (and_congr_right fun _ =>
    and_congr_right fun _ => by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l z.1]
      rfl)⟩
  obtain_dep ⟨X,F,ev⟩ := wc_map_exists_l z (nv_wf_l z edges)
  exact ⟨R,X,F,edges,ev⟩

/-- 对同一底层名字支撑，整张递归图沿满成员嵌入保持，故共同模型中的取值
    与外层对同一名字、同一接受集的取值相等。 -/
theorem nv_eval_image_l (z : M.Models ZF) (zN : N.Models ZF) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H S R X F : M.Domain} (edges : Nv_edges_d (M := M) H S R) (ev : Wc_map_d S R X F) :
    Nv_edges_d (M := N) (e H) (e S) (e R) ∧ Wc_map_d (e S) (e R) (e X) (e F) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have pair := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP z)) zN.1
  have embedEdges : Nv_edges_d (M := N) (e H) (e S) (e R) := by
    refine ⟨?_,fun s t => ⟨?_,?_⟩⟩
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := (full R p).mp hp
      obtain_dep ⟨s,t,pair⟩ := edges.pairs v hv
      exact ⟨e s,e t,image_kpair_l e full pair⟩
    · intro st
      obtain_dep ⟨a,b,ab,rfl,rfl⟩ := (image_entries_l e full edges.pairs s t).mp st
      obtain_dep ⟨aS,bS,p,pH,ap⟩ := (edges.read a b).mp ab
      exact ⟨mem.mpr aS,mem.mpr bS,e p,mem.mpr pH,(pair a p b).mp ap⟩
    · rintro ⟨sS,tS,p,pH,sp⟩
      obtain ⟨a,aS,rfl⟩ := (full S s).mp sS
      obtain ⟨b,bS,rfl⟩ := (full S t).mp tS
      obtain ⟨q,qH,rfl⟩ := (full H p).mp pH
      exact (pair a b R).mp ((edges.read a b).mpr ⟨aS,bS,q,qH,(pair a q b).mpr sp⟩)
  let ρ : Env M 4 := ⟨fun i => [S,R,X,F].get i,fun _ => H⟩
  let φ := wc_map_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have dm : φ.IsDelta0 := wc_map_delta_l ..
  exact ⟨embedEdges,(wc_map_sat_l zN.1 (image_env_l e ρ) ..).mp
    ((delta0_image_l e inj full dm ρ).mp ((wc_map_sat_l z.1 ρ ..).mpr ev))⟩

/-- 共同环境中的实际递归值与原 H 泛型扩张的名字商值相同。
    证明只在所求名字的成员前驱上使用外部可达性。 -/
theorem nv_eval_generic_l (z : M.Models ZF) (zN : N.Models ZF) {B R b : M.Domain}
    (O : Cond_order_d M B R b) {G : M.Domain → Prop} (gen : Generic_d M B R b G)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (j : (extension_l M z B R b G).Domain → N.Domain)
    (jf : ∀ a y, N.mem y (j a) ↔ ∃ x, (extension_l M z B R b G).mem x a ∧ j x = y)
    {H E V F : N.Domain} {S τ : M.Domain} (supp : Supp_d M B S) (ht : M.mem τ S)
    (hits : ∀ p, G p ↔ N.mem (e p) H) (hH : N.MemberSubset H (e B))
    (edges : Nv_edges_d (M := N) H (e S) E) (ev : Wc_map_d (e S) E V F) (acc : Acc M.mem τ)
    {x : (extension_l M z B R b G).Domain} (tx : Qval_d M B R b G τ x) : Rd_entry_d (e τ) (j x) F := by
  let L := extension_l M z B R b G
  have em {a c} : N.mem (e a) (e c) ↔ M.mem a c := image_member_l e ei ef
  have pair := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zN.1
  have claim t (a : Acc (Relation.TransGen M.mem) t) : ∀ (ht : M.mem t S) (x : L.Domain), Qval_d M B R b G t x →
      Rd_entry_d (e t) (j x) F := by
    induction a with
    | intro t _ ih =>
      intro ht x tx
      obtain_dep ⟨v,vV,tv⟩ := ev.function.2.1 (e t) (em.mpr ht)
      suffices h : v = j x from h ▸ tv
      apply zN.1.eq_of_same_members v (j x)
      intro y
      refine ((ev.graph_l.2 _ _ tv).2.2 y).trans ?_
      constructor
      · rintro ⟨s,sS,st,sy⟩
        obtain ⟨u,uS,rfl⟩ := (ef S s).mp sS
        obtain_dep ⟨_,_,p,pH,up⟩ := (edges.read _ _).mp st
        obtain ⟨q,qB,rfl⟩ := (ef B p).mp (hH p pH)
        have ent := (pair u q t).mpr up
        obtain_dep ⟨w,uw⟩ := name_value_l (R := R) (z := b) (U := G) ⟨S,uS,supp⟩
        have wv := ih u (entry_descent_l M ent) uS w uw
        have eq := (fn0_function_l (ZF.modelsKP zN) ev.function).1.2 (e u) (j w) y wv sy
        exact (jf x y).mpr ⟨w,(qval_mem_l O z gen tx).mpr ⟨u,q,ent,(hits q).mpr pH,uw⟩,eq⟩
      · intro hy
        obtain ⟨w,wx,rfl⟩ := (jf x y).mp hy
        obtain_dep ⟨u,p,ent,pG,uw⟩ := (qval_mem_l O z gen tx).mp wx
        have uS := (supp_entry_l M supp ht ent).1
        exact ⟨e u,em.mpr uS,(edges.read _ _).mpr ⟨em.mpr uS,em.mpr ht,e p,(hits p).mp pG,(pair u p t).mp ent⟩,
          ih u (entry_descent_l M ent) uS w uw⟩
  exact claim τ acc.transGen ht x tx

/-- 同一滤子在共同背景中的递归取值精确等于原扩张中名字的像。 -/
theorem nv_value_image_l (z : M.Models ZF) (zN : N.Models ZF) {B R b : M.Domain}
    (O : Cond_order_d M B R b) {G : M.Domain → Prop} (gen : Generic_d M B R b G)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (j : (extension_l M z B R b G).Domain → N.Domain)
    (jf : ∀ a y, N.mem y (j a) ↔ ∃ x, (extension_l M z B R b G).mem x a ∧ j x = y)
    {H : N.Domain} {S τ : M.Domain} (supp : Supp_d M B S) (ht : M.mem τ S)
    (hits : ∀ p, G p ↔ N.mem (e p) H) (hH : N.MemberSubset H (e B))
    (acc : Acc M.mem τ) {x : (extension_l M z B R b G).Domain} (tx : Qval_d M B R b G τ x) :
    ∀ y, Nv_value_d H (e S) (e τ) y ↔ y = j x := by
  have τS := (@image_member_l M N e ei ef τ S).mpr ht
  have read {A V F} (edges : Nv_edges_d H (e S) A) (ev : Wc_map_d (e S) A V F) :=
    nv_eval_generic_l z zN O gen e ei ef j jf supp ht hits hH edges ev acc tx
  intro y
  constructor
  · rintro ⟨_,A,V,F,edges,ev,edge⟩
    exact (fn0_function_l (ZF.modelsKP zN) ev.function).1.2 _ _ _ edge (read edges ev)
  · rintro rfl
    obtain_dep ⟨A,V,F,edges,ev⟩ := nv_eval_exists_l zN H (e S)
    exact_pack ⟨τS,A,V,F,edges,ev,read edges ev⟩

open SetTheory.InnerModel in
/-- 名字支撑与 H 一旦进入共同传递模型，原 H 扩张的指定名字值也进入该模型。 -/
theorem nv_generic_in_transitive_l (z : M.Models ZF) (zN : N.Models ZF) {B R b : M.Domain}
    (O : Cond_order_d M B R b) {G : M.Domain → Prop} (gen : Generic_d M B R b G)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (j : (extension_l M z B R b G).Domain → N.Domain)
    (jf : ∀ a y, N.mem y (j a) ↔ ∃ x, (extension_l M z B R b G).mem x a ∧ j x = y)
    {H T : N.Domain} {S τ : M.Domain} (supp : Supp_d M B S) (ht : M.mem τ S)
    (hits : ∀ p, G p ↔ N.mem (e p) H) (hH : N.MemberSubset H (e B))
    (trans : N.TransitiveSet T) (HS : N.mem H T) (SS : N.mem (e S) T)
    {nt : Nonempty {x // N.mem x T}} (native : (rt_model_l T nt).Models ZF) (acc : Acc M.mem τ)
    {x : (extension_l M z B R b G).Domain} (tx : Qval_d M B R b G τ x) :
    ∃ E V F, N.mem F T ∧ Nv_edges_d (M := N) H (e S) E ∧ Wc_map_d (e S) E V F ∧
      Rd_entry_d (e τ) (j x) F ∧ N.mem (j x) T := by
  let U := rt_model_l T nt
  let i : U.Domain → N.Domain := Subtype.val
  have fi (a : U.Domain) y : N.mem y (i a) ↔ ∃ p : U.Domain, U.mem p a ∧ i p = y :=
    ⟨fun h => ⟨⟨y,trans a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hp,eq⟩ => eq ▸ hp⟩
  obtain_dep ⟨E,V,F,er,ev⟩ := nv_eval_exists_l native (⟨H,HS⟩ : U.Domain) ⟨e S,SS⟩
  obtain_dep ⟨er,ev⟩ := nv_eval_image_l native zN i (fun _ _ eq => Subtype.ext eq) fi er ev
  have vb := nv_eval_generic_l z zN O gen e ei ef j jf supp ht hits hH er ev acc tx
  exact_pack ⟨E.val,V.val,F.val,F.property,er,ev,vb,trans V.val V.property (j x) (ev.function.bound_l vb).2⟩

end YesMetaZFC.Model.Forcing.Internal
