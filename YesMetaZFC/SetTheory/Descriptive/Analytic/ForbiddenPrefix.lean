import YesMetaZFC.SetTheory.Descriptive.Analytic.WeakWordPath
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 有限禁止词的实际前缀树 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}}

set_predicate Af_avoid_d / af_avoid_m (B f) in M :=
  ⟪∀ b ∈ B, ¬ (b ⊆ f)⟫

theorem af_avoid_delta_l {n} (B f : Term n) : (af_avoid_m B f).IsDelta0 :=
  .forallMem _ (.neg (.atom _ _ _))

set_predicate Af_edge_pair_d / af_edge_pair_m (ω X T p) in M :=
  ⟪∃ t ∈ T, ∃ s ∈ T, kpair0_sat_l(p,t,s) ∧ Tb_step_d(ω,X,s,t)⟫

theorem af_edge_entry_l (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω X T R s t : M.Domain} (row : ∀ p, M.mem p R ↔ Af_edge_pair_d ω X T p) :
    Rd_entry_d t s R ↔ M.mem s T ∧ M.mem t T ∧ Tb_step_d ω X s t := by
  constructor
  · rintro ⟨p,c,hp⟩
    obtain_dep ⟨u,hu,v,hv,d,step⟩ := (row p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    exact ⟨hv,hu,step⟩
  · rintro ⟨hs,ht,step⟩
    obtain_dep ⟨p,c⟩ := pair t s
    exact ⟨p,c,(row p).mpr ⟨t,ht,s,hs,c,step⟩⟩

/-- 在旧词空间及其平方中分离实际树与实际单步延长关系。 -/
theorem af_tree_exists_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω X L P B : M.Domain}
    (square : ∀ p, M.mem p P ↔ ∃ s, M.mem s L ∧ ∃ t, M.mem t L ∧ KPair_d M p s t) :
    ∃ T R, (∀ s, M.mem s T ↔ M.mem s L ∧ Af_avoid_d B s) ∧ Tree_d L T ∧
      ∀ p, M.mem p R ↔ Af_edge_pair_d ω X T p := by
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  let φ : Delta0UnarySchema 1 := {code := closedₛ af_avoid_m (.bound 1) .newest, delta0 := deltaₛ af_avoid_delta_l ..}
  obtain_dep ⟨T,hT⟩ := sep φ ρ L
  have tree s : M.mem s T ↔ M.mem s L ∧ Af_avoid_d B s :=
    (hT s).trans (and_congr_right fun _ => readₛ af_avoid_sat_l (ρ.push s) (.bound 1) .newest)
  let σ : Env M 3 := ⟨fun i => [ω,X,T].get i,fun _ => T⟩
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ af_edge_pair_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (tb_step_delta_l ..))) }
  obtain_dep ⟨R,hR⟩ := sep ψ σ P
  have row p : M.mem p R ↔ Af_edge_pair_d ω X T p := by
    refine (hR p).trans ((and_congr_right fun _ =>
      af_edge_pair_sat_l ext (σ.push p) (.bound 1) (.bound 2) (.bound 3) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(square p).mpr
      (h.elim fun t ⟨ht,s,hs,c,_⟩ => ⟨t,((tree t).mp ht).1,s,((tree s).mp hs).1,c⟩),h⟩⟩
  refine ⟨T,R,tree,⟨fun s hs => ((tree s).mp hs).1,?_⟩,row⟩
  intro s hs t ht ts
  exact (tree t).mpr ⟨ht,fun b hb bt => ((tree s).mp hs).2 b hb (fun p hp => ts p (bt p hp))⟩

/-- 成员满像保留同一棵禁止词树及其全部原始边。 -/
theorem af_tree_image_l {N : Structure.{v}} (ext : Extensional M) (ext' : Extensional N)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    (k : M.Domain → N.Domain) (ki : Function.Injective k)
    (full : ∀ a x, N.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    {ω X L B T R : M.Domain}
    (tree : ∀ s, M.mem s T ↔ M.mem s L ∧ Af_avoid_d B s)
    (edge : ∀ p, M.mem p R ↔ Af_edge_pair_d ω X T p) :
    (∀ s, N.mem s (k T) ↔ N.mem s (k L) ∧ Af_avoid_d (k B) s) ∧
    (∀ p, N.mem p (k R) ↔ Af_edge_pair_d (k ω) (k X) (k T) p) := by
  have mem {a b} : N.mem (k a) (k b) ↔ M.mem a b := Model.Forcing.Internal.image_member_l k ki full
  have avoid s : Af_avoid_d B s ↔ Af_avoid_d (k B) (k s) := by
    let ρ : Env M 2 := ⟨Fin.cases B (fun _ => s),fun _ => s⟩
    exact (af_avoid_sat_l ρ (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l k ki full (af_avoid_delta_l (.bound 0) (.bound 1)) ρ).trans
        (af_avoid_sat_l (image_env_l k ρ) (.bound 0) (.bound 1)))
  have step s t : Tb_step_d ω X s t ↔ Tb_step_d (k ω) (k X) (k s) (k t) := by
    let ρ : Env M 4 := ⟨fun i => [ω,X,s,t].get i,fun _ => s⟩
    exact (tb_step_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l k ki full (tb_step_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).trans
        (tb_step_sat_l ext' (image_env_l k ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  constructor
  · intro s
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := (full T s).mp h
      exact ⟨mem.mpr ((tree t).mp ht).1,(avoid t).mp ((tree t).mp ht).2⟩
    · rintro ⟨h,a⟩
      obtain ⟨t,ht,rfl⟩ := (full L s).mp h
      exact mem.mpr ((tree t).mpr ⟨ht,(avoid t).mpr a⟩)
  · intro p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := (full R p).mp hp
      obtain_dep ⟨t,ht,s,hs,c,a⟩ := (edge q).mp hq
      exact_pack ⟨k t,mem.mpr ht,k s,mem.mpr hs,Model.Forcing.Internal.image_kpair_l k full c,(step s t).mp a⟩
    · rintro ⟨t,ht,s,hs,c,a⟩
      obtain ⟨u,hu,rfl⟩ := (full T t).mp ht
      obtain ⟨v,hv,rfl⟩ := (full T s).mp hs
      obtain_dep ⟨q,hq⟩ := pair u v
      exact (full R p).mpr ⟨q,(edge q).mpr ⟨u,hu,v,hv,hq,(step v u).mpr a⟩,
        kpair_unique_l N ext' (Model.Forcing.Internal.image_kpair_l k full hq) c⟩

private set_predicate Af_read_pair_d / af_read_pair_m (ω X L f p) in M :=
  ⟪∃ n ∈ ω, ∃ s ∈ L, kpair0_sat_l(p,n,s) ∧ Fn0_d(n,X,s) ∧ s ⊆ f⟫

/-- 全长读数避开禁止词，当且仅当实际树有内部 ω 下降列。
    下降列可从任意内部有限长度开始。 -/
theorem af_desc_iff_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω X L P Q B T R : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ n, M.mem n ω ∧ Fn0_d n X s)
    (letters : ∀ p, M.mem p P ↔ ∃ n, M.mem n ω ∧ ∃ x, M.mem x X ∧ KPair_d M p n x)
    (words : ∀ p, M.mem p Q ↔ ∃ n, M.mem n ω ∧ ∃ s, M.mem s L ∧ KPair_d M p n s)
    (forbidden : M.MemberSubset B L)
    (tree : ∀ s, M.mem s T ↔ M.mem s L ∧ Af_avoid_d B s)
    (edges : ∀ s t, Rd_entry_d t s R ↔ M.mem s T ∧ M.mem t T ∧ Tb_step_d ω X s t) :
    (∃ f, Fn0_d ω X f ∧ Af_avoid_d B f) ↔
      ∃ H, Fn0_d ω L H ∧ Wf_desc_d R H := by
  constructor
  · rintro ⟨f,ff,avoid⟩
    let ρ : Env M 4 := ⟨fun i => [ω,X,L,f].get i,fun _ => f⟩
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ af_read_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (fn0_delta_l ..) (.atom _ _ _)))) }
    obtain_dep ⟨H,hH⟩ := sep φ ρ Q
    have row p : M.mem p H ↔ Af_read_pair_d ω X L f p := by
      refine (hH p).trans ((and_congr_right fun _ =>
        af_read_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans ?_)
      exact ⟨And.right,fun h => ⟨(words p).mpr
        (h.elim fun n ⟨hn,s,hs,c,_⟩ => ⟨n,hn,s,hs,c⟩),h⟩⟩
    have read n s : Rd_entry_d n s H ↔
        M.mem n ω ∧ M.mem s L ∧ Fn0_d n X s ∧ M.MemberSubset s f := by
      constructor
      · rintro ⟨p,c,ph⟩
        obtain_dep ⟨i,iw,t,tL,d,ft,tf⟩ := (row p).mp ph
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
        exact ⟨iw,tL,ft,tf⟩
      · rintro ⟨nw,sL,fs,sf⟩
        obtain_dep ⟨p,c⟩ := pair n s
        exact ⟨p,c,(row p).mpr ⟨n,nw,s,sL,c,fs,sf⟩⟩
    refine ⟨H,⟨fun p hp => (words p).mp ((hH p).mp hp).1,?_,?_⟩,?_⟩
    · intro n nw
      obtain_dep ⟨s,fs,sf⟩ := aw_prefix_l ext sep ff (ord.transitive n nw)
      have sL := (space s).mpr ⟨n,nw,fs⟩
      exact ⟨s,sL,(read n s).mpr ⟨nw,sL,fs,sf⟩⟩
    · intro n _ s _ t _ ns nt
      obtain_dep ⟨_,_,fs,sf⟩ := (read n s).mp ns
      obtain_dep ⟨_,_,ft,tf⟩ := (read n t).mp nt
      exact ext.eq_of_same_members s t fun p =>
        ⟨aw_prefix_mono_l ext ff fs ft sf tf (fun _ h => h) p,
          aw_prefix_mono_l ext ff ft fs tf sf (fun _ h => h) p⟩
    · intro i j s t ij is jt
      obtain_dep ⟨iw,sL,fs,sf⟩ := (read i s).mp is
      obtain_dep ⟨jw,tL,ft,tf⟩ := (read j t).mp jt
      have accept {w : M.Domain} (wL : M.mem w L) (wf : M.MemberSubset w f) : M.mem w T :=
        (tree w).mpr ⟨wL,fun b hb bw => avoid b hb (fun p hp => wf p (bw p hp))⟩
      exact (edges s t).mpr ⟨accept sL sf,accept tL tf,i,iw,j,jw,fs,ft,ij,
        aw_prefix_mono_l ext ff fs ft sf tf (fun x hx => (ij x).mpr (.inl hx))⟩
  · rintro ⟨H,path,down⟩
    have node i s (is : Rd_entry_d i s H) : M.mem s T := by
      obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i (path.bound_l is).1
      obtain_dep ⟨t,_,jt⟩ := path.2.1 j jw
      exact ((edges s t).mp (down i j s t ij is jt)).1
    have next i j s t (ij : M.SuccessorOf j i) (is : Rd_entry_d i s H) (jt : Rd_entry_d j t H) :=
      ((edges s t).mp (down i j s t ij is jt)).2.2
    have word t (ht : M.mem t L) := (space t).mp ht
    obtain_dep ⟨f,ff,read⟩ := aw_path_union_l ext sep hw ord letters word path next
    refine ⟨f,ff,fun b hb bf => ?_⟩
    obtain_dep ⟨n,nw,fb⟩ := word b (forbidden b hb)
    obtain_dep ⟨t,tL,nt⟩ := path.2.1 n nw
    obtain_dep ⟨m,mw,ft⟩ := word t tL
    have tf : M.MemberSubset t f := fun p hp => (read p).mpr ⟨n,t,nt,hp⟩
    have nm := (aw_path_length_l ext sep hw ord path next n t nt).1 m mw ft
    exact ((tree t).mp (node n t nt)).2 b hb (aw_prefix_mono_l ext ff fb ft bf tf nm)

end YesMetaZFC.SetTheory.Descriptive
