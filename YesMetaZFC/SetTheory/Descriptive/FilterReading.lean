import YesMetaZFC.SetTheory.Descriptive.UniversallyBaire
open scoped YesMetaZFC.Tactic.Slim

/-! # 用滤子连续读取实数

给条件贴上有限实数前缀。只取恰好读出一个实数的滤子作空间的点。
基本开集 [p] 由包含 p 的点组成，允许为空。由泛 Baire 性得到的一列
无处稠密例外集，逐个变成条件序中的稠密集，不需要外部的可数性假设。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Topology
universe u
variable {M : Structure.{u}}

set_predicate Ul_filter_d / ul_filter_m (P R H) in M :=
  ⟪H ⊆ P ∧ (∃ p ∈ H, ¬ ⊥) ∧
    (∀ p ∈ H, ∀ q ∈ P, Rd_entry_d(p, q, R) → q ∈ H) ∧
    ∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, Rd_entry_d(r, p, R) ∧ Rd_entry_d(r, q, R)⟫

set_predicate Ul_read_d / ul_read_m (ω L H x) in M :=
  ⟪∀ n ∈ ω, ∀ s, Fn0_d(n, ω, s) → (s ⊆ x ↔ ∃ p ∈ H, Rd_entry_d(p, s, L))⟫

set_predicate Ul_dense_d / ul_dense_m (ω P R D) in M :=
  ⟪∀ i ∈ ω, ∀ p ∈ P, ∃ q ∈ P, Rd_entry_d(q, p, R) ∧ Rd_entry_d(i, q, D)⟫

set_predicate Ul_meets_d / ul_meets_m (ω H D) in M :=
  ⟪∀ i ∈ ω, ∃ q ∈ H, Rd_entry_d(i, q, D)⟫

set_predicate Ul_safe_d / ul_safe_m (ω A P R L p D) in M :=
  ⟪∀ H, Ul_filter_d(P, R, H) → p ∈ H → Ul_meets_d(ω, H, D) →
    ∀ x, Fn0_d(ω, ω, x) → Ul_read_d(ω, L, H, x) → x ∈ A⟫

/-- 在条件 p 下，一列稠密集足以保证所有成功读出的实数都属于 A。 -/
set_predicate Ul_side_d / ul_side_m (ω A P R L p) in M :=
  ⟪∃ D, Ul_dense_d(ω, P, R, D) ∧ Ul_safe_d(ω, A, P, R, L, p, D)⟫

private set_predicate Ul_open_d / ul_open_m (X U) in M :=
  ⟪U ⊆ X ∧ ∀ H ∈ U, ∃ p ∈ H, ∀ K ∈ X, p ∈ K → K ∈ U⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

private theoremₛ ul_topology_l {P R X} (filters : ∀ H, M.mem H X → Ul_filter_d P R H) :
    ∃ σ, Top_d X σ ∧ ∀ U, M.mem U σ ↔ Ul_open_d X U := by
  letₛ σ := ⟪U ∈ (𝒫(X) as Z) | Ul_open_d(X, U)⟫
  have opens U : M.mem U σ ↔ Ul_open_d X U :=
    (hσ U).trans ⟨And.right, fun h => ⟨(hZ U).mpr h.1, h⟩⟩
  refine ⟨σ, ⟨fun U hU => ((opens U).mp hU).1, (opens X).mpr ⟨fun _ h => h, ?_⟩, ?_, ?_, ?_⟩, opens⟩
  · intro H hH
    obtain ⟨p,hp,_⟩ := (filters H hH).2.1
    exact ⟨p,hp,fun _ h _ => h⟩
  · letₛ e := ⟪∅[M]⟫
    exact ⟨e,he,(opens e).mpr ⟨fun p hp => (he p hp).elim,fun p hp => (he p hp).elim⟩⟩
  · intro U V hU hV
    letₛ W := ⟪H ∈ U | H ∈ V⟫
    have u := (opens U).mp hU
    have v := (opens V).mp hV
    refine ⟨W,hW,(opens W).mpr ⟨fun H h => u.1 H ((hW H).mp h).1,?_⟩⟩
    intro H hH
    obtain ⟨hu,hv⟩ := (hW H).mp hH
    obtain ⟨p,hp,pu⟩ := u.2 H hu
    obtain ⟨q,hq,qv⟩ := v.2 H hv
    have f := filters H (u.1 H hu)
    obtain ⟨r,hr,rp,rq⟩ := f.2.2.2 p hp q hq
    refine ⟨r,hr,fun K hk rk => (hW K).mpr ?_⟩
    have g := (filters K hk).2.2.1 r rk
    exact ⟨pu K hk (g p (f.1 p hp) rp),qv K hk (g q (f.1 q hq) rq)⟩
  · intro A hA
    letₛ U := ⟪⋃A⟫
    refine ⟨U,hU,(opens U).mpr ⟨fun H h => ?_,fun H h => ?_⟩⟩
    · obtain ⟨V,hv,hH⟩ := (hU H).mp h
      exact ((opens V).mp (hA V hv)).1 H hH
    · obtain ⟨V,hv,hH⟩ := (hU H).mp h
      obtain ⟨p,hp,neigh⟩ := ((opens V).mp (hA V hv)).2 H hH
      exact ⟨p,hp,fun K hk pk => (hU K).mpr ⟨V,hv,neigh K hk pk⟩⟩

private theoremₛ ul_read_unique_l {ω B S L H x y} (space : Baire_d I ω B)
    (seq : Fseq_space_d I ω ω S) (hx : M.mem x B) (hy : M.mem y B)
    (rx : Ul_read_d ω L H x) (ry : Ul_read_d ω L H y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨s,t,U,V,hs,_,u,_,xu,yv,disj⟩ := ds_separate_l I hZF space.1 space.2 seq hx hy ne
  obtain ⟨n,hn,fn⟩ := (seq s).mp hs
  have fs := fn0_of_function_l (ZF.modelsKP hZF) fn
  have sy := (ry n hn s fs).mpr ((rx n hn s fs).mp ((u x).mp xu).2)
  exact disj y ⟨(u y).mpr ⟨hy,sy⟩,yv⟩

private theoremₛ ul_space_l {ω B τ A} (top : Ds_baire_top_d I ω B τ)
    (ub : Ub_top_d hZF ω B τ A) (P R L : M.Domain) :
    ∃ X σ E, (∀ H, M.mem H X ↔ Ul_filter_d P R H ∧ ∃ x, M.mem x B ∧ Ul_read_d ω L H x) ∧
      (∀ U, M.mem U σ ↔ Ul_open_d X U) ∧
      (∀ H x, M.mem H X → M.mem x B → Ul_read_d ω L H x → (M.mem H E ↔ M.mem x A)) ∧
      Tp_bp_d ω X σ E := by
  obtain ⟨S,seq,cyl⟩ := top
  have space := ub.baire
  letₛ X := ⟪H ∈ (𝒫(P) as W) | Ul_filter_d(P, R, H) ∧ ∃ x ∈ B, Ul_read_d(ω, L, H, x)⟫
  have points H : M.mem H X ↔ Ul_filter_d P R H ∧ ∃ x, M.mem x B ∧ Ul_read_d ω L H x :=
    (hX H).trans ⟨And.right,fun h => ⟨(hW H).mpr h.1.1,h⟩⟩
  obtain ⟨σ,topX,opens⟩ := ul_topology_l hZF (P := P) (R := R) (X := X) (fun H h => ((points H).mp h).1)
  letₛ (point) f := ⟪H ∈ X ↦ x ∈ B | x ∈ B ∧ Ul_read_d(ω, L, H, x)⟫ using I
  case unique =>
    exact fun _ _ _ _ a b => ul_read_unique_l hZF space seq a.1 b.1 a.2 b.2
  have cont : Tp_cont_d I X B σ τ f := by
    refine ⟨hf,?_⟩
    intro V hV
    letₛ U := ⟪H ∈ X | ∃ x ∈ V, Rd_entry_d(H, x, f)⟫
    refine ⟨U,(opens U).mpr ⟨fun H h => ((hU H).mp h).1,?_⟩,fun H => (hU H).trans
      ⟨And.right,fun h => ⟨h.elim (fun x hx => ((ef H x).mp hx.2).1),h⟩⟩⟩
    intro H hH
    obtain ⟨_,x,hx,fx⟩ := (hU H).mp hH
    obtain ⟨s,hs,sx,nh⟩ := ((cyl V).mp hV).2 x hx
    obtain ⟨n,hn,fn⟩ := (seq s).mp hs
    have fs := fn0_of_function_l (ZF.modelsKP hZF) fn
    obtain ⟨p,hp,ps⟩ := (((ef H x).mp fx).2.2 n hn s fs).mp sx
    refine ⟨p,hp,?_⟩
    intro K hK pk
    obtain ⟨y,hy,ry⟩ := ((points K).mp hK).2
    exact (hU K).mpr ⟨hK,y,nh y hy ((ry n hn s fs).mpr ⟨p,pk,ps⟩),(ef K y).mpr ⟨hK,hy,ry⟩⟩
  letₛ E := ⟪H ∈ X | ∃ x ∈ A, Rd_entry_d(H, x, f)⟫
  refine ⟨X,σ,E,points,opens,?_,ub.pullback X σ f E topX cont hE⟩
  intro H x hH hx rx
  have fx := (ef H x).mpr ⟨hH,hx,rx⟩
  exact (hE H).trans ⟨fun ⟨_,y,hy,fy⟩ => hf.1.2 H y x fy fx ▸ hy,fun ha => ⟨hH,x,ha,fx⟩⟩

/-- 任一无处稠密集均可在每个条件下用单个条件避开。
当 [p] 为空时 p 本身就满足要求。 -/
private theoremₛ ul_avoid_l {P R X σ N} (refl : ∀ p, M.mem p P → Rd_entry_d p p R)
    (filters : ∀ H, M.mem H X → Ul_filter_d P R H)
    (opens : ∀ U, M.mem U σ ↔ Ul_open_d X U) (thin : Tp_nwd_d X σ N)
    (p : M.Domain) (hp : M.mem p P) : ∃ q, M.mem q P ∧ Rd_entry_d q p R ∧ ∀ H, M.mem H N → ¬ M.mem q H := by
  classical
  letₛ U := ⟪H ∈ X | p ∈ H⟫
  by_cases ne : ∃ H, M.mem H U ∧ ¬ False
  · have u : M.mem U σ := (opens U).mpr ⟨fun H h => ((hU H).mp h).1,
      fun H h => ⟨p,((hU H).mp h).2,fun K hk pk => (hU K).mpr ⟨hk,pk⟩⟩⟩
    obtain ⟨V,v,⟨H,hv,_⟩,sub,disj⟩ := thin.2 U u ne
    obtain ⟨hx,ph⟩ := (hU H).mp (sub H hv)
    obtain ⟨t,th,all⟩ := ((opens V).mp v).2 H hv
    have f := filters H hx
    obtain ⟨q,qh,qp,qt⟩ := f.2.2.2 p ph t th
    refine ⟨q,f.1 q qh,qp,fun K hk qk => ?_⟩
    have kx := thin.1 K hk
    exact disj K (all K kx ((filters K kx).2.2.1 q qk t (f.1 t th) qt)) hk
  · exact ⟨p,hp,refl p hp,fun H h ph => ne ⟨H,(hU H).mpr ⟨thin.1 H h,ph⟩,id⟩⟩

/-- 同一张关系表的每个条件都能加细到某一侧。
这里的承诺只约束满足全部内部稠密要求的滤子。 -/
theoremₛ Ub_top_d.decide_l {ω B τ A P R L C} (ub : Ub_top_d hZF ω B τ A)
    (top : Ds_baire_top_d I ω B τ) (compl : ∀ x, M.mem x C ↔ M.mem x B ∧ ¬ M.mem x A)
    (refl : ∀ p, M.mem p P → Rd_entry_d p p R)
    (p : M.Domain) (hp : M.mem p P) :
    ∃ q, M.mem q P ∧ Rd_entry_d q p R ∧ (Ul_side_d ω A P R L q ∨ Ul_side_d ω C P R L q) := by
  classical
  obtain ⟨X,σ,E,points,opens,pre,_,O,ho,T,err,_,W,F,fn,thin,cover⟩ := ul_space_l hZF top ub P R L
  have filters H h := ((points H).mp h).1
  letₛ D := ⟪z ∈ (ω × P as Y) | ∃ i ∈ ω, ∃ q ∈ P, kpair_sat_l(z, i, q) ∧
    ∃ N ∈ W, Rd_entry_d(i, N, F) ∧ ∀ H ∈ N, q ∉ H⟫ using I
  have dense : Ul_dense_d ω P R D := by
    intro i hi a ha
    obtain ⟨N,hn,inF⟩ := fn.2.1 i hi
    obtain ⟨q,hq,qa,avoid⟩ := ul_avoid_l hZF refl filters opens (thin N hn) a ha
    obtain ⟨z,pair⟩ := (I).total i q
    exact ⟨q,hq,qa,z,pair,(hD z).mpr ⟨(hY z).mpr ⟨i,hi,q,hq,pair⟩,i,hi,q,hq,pair,N,hn,inF,avoid⟩⟩
  have correct H (filter : Ul_filter_d P R H) (meet : Ul_meets_d ω H D) x
      (real : Fn0_d ω ω x) (read : Ul_read_d ω L H x) :
      M.mem H X ∧ M.mem x B ∧ (M.mem x A ↔ M.mem H O) := by
    have hx := (ub.baire.2 x).mpr (fn0_function_l (ZF.modelsKP hZF) real)
    have hH := (points H).mpr ⟨filter,x,hx,read⟩
    have out : ¬ M.mem H T := by
      intro ht
      obtain ⟨i,hi,N,_,inF,hN⟩ := cover H ht
      obtain ⟨q,hq,z,pair,hz⟩ := meet i hi
      obtain ⟨_,j,_,r,_,pair',M₀,_,jm,avoid⟩ := (hD z).mp hz
      have e : q = r := by chaseₛ
      have e' : N = M₀ := by chaseₛ
      exact avoid H (e' ▸ hN) (e ▸ hq)
    exact ⟨hH,hx,(pre H x hH hx read).symm.trans
      ⟨fun h => Classical.byContradiction (fun n => out (err H (Or.inl ⟨h,n⟩))),
       fun h => Classical.byContradiction (fun n => out (err H (Or.inr ⟨h,n⟩)))⟩⟩
  by_cases hit : ∃ H, M.mem H O ∧ M.mem p H
  · obtain ⟨H,hH,ph⟩ := hit
    have op := (opens O).mp ho
    obtain ⟨r,rh,all⟩ := op.2 H hH
    have f := filters H (op.1 H hH)
    obtain ⟨q,qh,qp,qr⟩ := f.2.2.2 p ph r rh
    refine ⟨q,f.1 q qh,qp,Or.inl ⟨D,dense,?_⟩⟩
    intro K g qk meet x real read
    obtain ⟨hk,_,iff⟩ := correct K g meet x real read
    exact iff.mpr (all K hk (g.2.2.1 q qk r (f.1 r rh) qr))
  · refine ⟨p,hp,refl p hp,Or.inr ⟨D,dense,?_⟩⟩
    intro H f ph meet x real read
    obtain ⟨_,hx,iff⟩ := correct H f meet x real read
    exact (compl x).mpr ⟨hx,fun ha => hit ⟨H,iff.mp ha,ph⟩⟩

end YesMetaZFC.SetTheory.Descriptive
