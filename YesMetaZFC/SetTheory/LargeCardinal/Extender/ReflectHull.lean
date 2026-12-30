import YesMetaZFC.SetTheory.CountableClubFilter
import YesMetaZFC.Model.SetTheory.LevyReflection.Hereditary
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.SetTheory.CumulativeRegularCover
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 有限反射层的实际可数壳

先反射到极限秩层，再在拥有它的正则秩层中取壳。外层提供完整源证书，
内层原像提供读取有限代表所需的闭性；不要求反射高度正则。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 在任意给定集合上得到一整个 club，每一员都是一个合格壳的精确迹。 -/
theoremₛ ep_finite_club_l {ω} (hω : M.IsOmega ω) {n}
    (v : Fin n → M.Domain) (Φ : List Lr_formula) (Ω : M.Domain) :
    Cc_on_club_d I ω Ω fun N =>
    ∃ B R b K U S u J C V π,
      (∀ x, M.mem x N ↔ M.mem x Ω ∧ ∃ y, Rd_entry_d y x π) ∧
      Ep_source_d I ω ω K B R ∧ Ep_source_d I ω ω J U S ∧ Smem_d I b B R ∧ Smem_d I u U S ∧
      Smap_d I ω b u B U π ∧ M.CardinalLessOrEqual I B ω ∧ M.mem C B ∧ Fs_read_d ω C ∧ M.TransitiveSet V ∧
      Rd_entry_d C V π ∧ (∃ θ, M.IsLimitOrdinal θ ∧ M.mem ω θ ∧ H_d I θ V) ∧
      (∀ q ∈ Φ, Lr_reflect_d q.2.val V) ∧ ∀ i, ∃ x, M.mem x C ∧ Rd_entry_d x (v i) π := by
  haveₛ⟨A, _, aset⟩ := ZF.finite_params_l I hZF hω (Fin.cases ω v)
  haveₛ⟨θ, V, rank, limit, wt₀, hh, hA, reflect⟩ := ZFC.lr_hereditary_l hZFC hω Φ A
  have vt := v_transitive_l I rank
  have hωV := vt A hA ω ((aset ω).mpr ⟨0, rfl⟩)
  have hv i : M.mem (v i) V := vt A hA (v i) ((aset (v i)).mpr ⟨i.succ, rfl⟩)
  let w : Fin (n + 4) → M.Domain := Fin.cases ω (Fin.cases V (Fin.cases θ (Fin.cases Ω v)))
  haveₛ⟨P, finite, pset⟩ := ZF.finite_params_l I hZF hω w
  haveₛ⟨δ, U, regular, above, outer, hP⟩ := ZFC.v_regular_cover_l I hZFC hω P
  have ut := v_transitive_l I outer
  have owned i : M.mem (w i) U := ut P hP (w i) ((pset (w i)).mpr ⟨i, rfl⟩)
  haveₛ⟨J, seq⟩ := ZF.fseq_space_exists_l I hZF hω ω
  haveₛ⟨S, target⟩ := ep_regular_source_l hZFC hω above regular outer above (fun _ h => h) seq
  haveₛ⟨u, mu⟩ := target.code
  obtainₛ A₀, seed := ⟪ω ∪ P⟫
  obtainₛ id, identity := ⟪idₛ(ω)⟫ using I
  have small := ZF.countable_union_two_l I hZF hω ⟨id, identity.1⟩
    (ZF.finite_countable_l I hZF hω finite) seed
  have inside x (hx : M.mem x A₀) : M.mem x U :=
    ((seed x).mp hx).elim (ut ω (owned 0) x) (ut P hP x)
  haveₛ⟨D₀,club,hulls⟩ := selem_trace_club_l I hZFC hω mu.1 inside small (ut Ω (owned 3))
  refine ⟨D₀,club,?_⟩
  intro N nd
  haveₛ⟨X,d,T,sub,elem,cover,sz,trace⟩ := hulls _ nd
  haveₛ⟨B,F,π,b,R,bt,collapse,bij,inverse,mb,hj⟩ := selem_collapse_l hZF hω ut mu sub elem
  haveₛ⟨_,number⟩ := sz
  have count := ZF.exists_compositionInjection hZF I bij.1 number
  have hit x : M.mem x N ↔ M.mem x Ω ∧ ∃ y, Rd_entry_d y x π := by
    refine (trace x).trans ⟨fun ⟨xx,xo⟩ => ⟨xo,(bij.2 _ xx).imp fun _ h => h.2⟩,?_⟩
    rintro ⟨xo,y,yx⟩
    exact ⟨bij.1.1.output_mem_of_pairMember yx,xo⟩
  have preimage x (hx : M.mem x A₀) : ∃ y, Rd_entry_d y x π := by
    chaseₛ [collapse, collapse.function]
  have param i : ∃ x, Rd_entry_d x (w i) π :=
    preimage (w i) ((seed (w i)).mpr (Or.inr ((pset (w i)).mpr ⟨i, rfl⟩)))
  have rel x y a c (hx : Rd_entry_d x a π) (hy : Rd_entry_d y c π) := hj.member_l I hZF hω mb mu hx hy
  obtainₛ W, ws := ⟪ω ∪ {ω}⟫
  have wt : M.TransitiveSet W := by
    intro x hx y hy
    apply (ws y).mpr
    exact Or.inl (((ws x).mp hx).elim (fun hx => hω.transitive (ZF.modelsKP hZF) x hx y hy) (fun e => e ▸ hy))
  obtain ⟨wb, fixed⟩ := mem_embedding_fixed_l hZF bt hj.1 rel wt (fun x hx => by
    rcases (ws x).mp hx with hx | rfl
    · exact preimage x ((seed x).mpr (Or.inl hx))
    · exact param 0)
  have hωW := (ws ω).mpr (Or.inr rfl)
  have hωB := wb ω hωW
  have hωπ := fixed ω hωW
  haveₛ⟨K, source⟩ := target.pull_l hZF bt hωB mb mu hj hωB (hω.isOrdinal (ZF.modelsKP hZF)) (fun _ h => h)
  haveₛ⟨C, hCV⟩ := param 1
  obtain ⟨α, hαθ⟩ := param 2
  chaseₛ as hC : M.mem C B
  have hωC := (rel ω C ω V hωπ hCV).mpr hωV
  haveₛ⟨D, H, hD, hH, certificate, _⟩ := vr_source_l hZF outer regular.isLimitOrdinal
    (ZF.v_ordinal_height_l hZF outer limit.1 (owned 2)) rank
  have rc := (hj.hierarchy_l hZF hω bt ut mb mu hαθ hCV).mpr ⟨D, H, hD, hH, fun t _ => certificate t⟩
  have lc := (hj.limit_l hZF hω bt ut mb mu hαθ).mpr limit
  refine_pack ⟨B, R, b, K, U, S, u, J, C, V, π, hit, source, target, mb, mu, hj, count, hC,
    source.rank_read_source_l hZF hC rc lc hωC, vt, hCV, ⟨θ,limit,wt₀,hh⟩, reflect, fun i => ?_⟩
  obtainₛ x from param i.succ.succ.succ.succ
  exact ⟨x, (rel x C (v i) V hx hCV).mpr (hv i), hx⟩

theoremₛ ep_finite_hull_l {ω} (hω : M.IsOmega ω) {n}
    (v : Fin n → M.Domain) (Φ : List Lr_formula) :
    ∃ B R b K U S u J C V π,
      Ep_source_d I ω ω K B R ∧ Ep_source_d I ω ω J U S ∧ Smem_d I b B R ∧ Smem_d I u U S ∧
      Smap_d I ω b u B U π ∧ M.CardinalLessOrEqual I B ω ∧ M.mem C B ∧ Fs_read_d ω C ∧ M.TransitiveSet V ∧
      Rd_entry_d C V π ∧ (∃ θ, M.IsLimitOrdinal θ ∧ M.mem ω θ ∧ H_d I θ V) ∧
      (∀ q ∈ Φ, Lr_reflect_d q.2.val V) ∧ ∀ i, ∃ x, M.mem x C ∧ Rd_entry_d x (v i) π := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rest⟩ :=
    (ep_finite_club_l hZFC hω v Φ ω).some_l hZF hω
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,rest⟩

theoremₛ ep_reflect_hull_l {ω} (hω : M.IsOmega ω) {n m}
    (v : Fin n → M.Domain) (φ : Formula 1 m) (hφ : φ.FreeClosed) :
    ∃ B R b K U S u J C V π,
      Ep_source_d I ω ω K B R ∧ Ep_source_d I ω ω J U S ∧ Smem_d I b B R ∧ Smem_d I u U S ∧
      Smap_d I ω b u B U π ∧ M.CardinalLessOrEqual I B ω ∧ M.mem C B ∧ Fs_read_d ω C ∧ M.TransitiveSet V ∧
      Rd_entry_d C V π ∧ Lr_reflect_d φ V ∧ ∀ i, ∃ x, M.mem x C ∧ Rd_entry_d x (v i) π := by
  haveₛ⟨B,R,b,K,U,S,u,J,C,V,π,sb,su,mb,mu,map,count,cb,read,vt,cv,_,refs,params⟩ :=
    ep_finite_hull_l hZFC hω v [⟨m,φ,hφ⟩]
  exact ⟨B,R,b,K,U,S,u,J,C,V,π,sb,su,mb,mu,map,count,cb,read,vt,cv,
    refs ⟨m,φ,hφ⟩ (List.mem_cons_self ..),params⟩

end YesMetaZFC.SetTheory.LargeCardinal
