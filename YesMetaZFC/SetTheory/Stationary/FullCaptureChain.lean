import YesMetaZFC.SetTheory.Stationary.FullCaptureStep
import YesMetaZFC.SetTheory.Stationary.CaptureUnion
import YesMetaZFC.SetTheory.Card.Cofinality.Schedule
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 全塔小壳的超限捕获

在 κ 的每个真初段保持小壳，极限阶段取有向并。每个下标共尾出现，
因此终壳里的每个低下标都曾在出现之后被处理。端延伸保护已捕获条件的支撑。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u

section Syntax
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fsp_row_d / fsp_row_m (ω κ K H X₀ S E i f Y) in M using I :=
  ⟪Bh_elem_d(ω,H,Y) ∧ Ch_keep_d(K,X₀,Y) ∧ (i ∈ κ → Fsp_small_d(κ,Y)) ∧
    (∀ j X, Formula.satisfies_orderedPairMem_iff(j,X,f) → Ch_keep_d(K,X,Y) ∧
      (Formula.satisfies_isSuccessor_iff(i,j) → ∀ n e, Formula.satisfies_orderedPairMem_iff(j,n,S) →
        n ∈ X → Formula.satisfies_orderedPairMem_iff(n,e,E) → Ch_capture_d(e,Y))) ∧
    (Formula.satisfies_isLimitOrdinal_iff(i) → ∀ x ∈ Y,
      ∃ j X, Formula.satisfies_orderedPairMem_iff(j,X,f) ∧ x ∈ X)⟫

private set_predicate Fsp_next_d / fsp_next_m (ω κ K H X₀ S E f Y) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,f) ∧ Fsp_row_d(ω,κ,K,H,X₀,S,E,i,f,Y)⟫

end Syntax

variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 从真实 club 表作超限端延伸，捕获并壳遇到的全部临界点以下任务。 -/
theorem fsp_fixed_capture_l {ω κ K U T D E F χ H X₀ c₀ R₀ u C Q L S G : M.Domain}
    (hw : M.IsOmega ω) (regκ : M.IsRegularCardinal I κ) (wκ : M.mem ω κ)
    (rank : V_d I κ K) (pow : M.IsPowerSetOf U K)
    (low : Smem_d I c₀ U R₀) (skolem : Ssk_d I ω c₀ U u C Q L S G)
    (ef : M.IsSetFunctionFromTo I E κ U) (ff : M.IsSetFunctionFromTo I F κ D)
    (table : ∀ n e f, Rd_entry_d n e E → Rd_entry_d n f F →
      M.IsSetFunctionFromTo I f T U ∧ M.MemberSubset e K ∧
      ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem e X →
        Fs_closed_d I ω f X → Fsp_extend_d I ω κ K U e X)
    (regχ : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hered : H_d I χ H)
    (elem₀ : Bh_elem_d I ω H X₀) (small₀ : Fsp_small_d I κ X₀)
    (inside : ∀ i : Fin 7, M.mem ([ω,κ,K,E,F,L,G].get i) X₀) :
    ∃ Y, Bh_elem_d I ω H Y ∧ Ch_keep_d K X₀ Y ∧
      ∀ n e, M.mem n Y → Rd_entry_d n e E → Ch_capture_d e Y := by
  let kp := ZF.modelsKP Z
  let limκ := regκ.isLimitOrdinal
  have infκ : M.IsInfiniteCardinal I ω κ := ⟨regκ.isCardinal,
    ZF.exists_inclusionInjection Z I (limκ.1.transitive ω wκ)⟩
  obtain ⟨s,sf,visits⟩ := ZF.ord_repeat_l I Z hw infκ
  obtain ⟨θ,oθ,sθ⟩ := KP.ordinal_successor_l kp limκ.1
  let ρ : Env M 7 := ⟨fun i => [E,s,X₀,H,K,κ,ω].get i,fun _ => H⟩
  let φ : BinarySchema 7 := {code := closedₛ (fsp_next_m (𝒞 := kpair_convention_l)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read f Y : φ.denote ρ f Y ↔ ∃ i, M.IsDomainOf I i f ∧ Fsp_row_d I ω κ K H X₀ s E i f Y :=
    readₛ fsp_next_sat_l I Z.1 ..
  have row {i f j X} (r : M.IsRecursiveSequence I (φ.denote ρ) f i) (jx : Rd_entry_d j X f) :
      ∃ t, M.IsRestrictionOf I t f j ∧ Fsp_row_d I ω κ K H X₀ s E j t X := by
    have ji := (r.1.2.2 j).mpr ⟨X,jx⟩
    obtain ⟨t,cut,op⟩ := r.2 j ji X jx
    obtain ⟨k,dom,law⟩ := (read t X).mp op
    have eq := Z.1.eq_of_same_members k j fun x => (dom x).trans (((r.1.restriction ji cut).2.2 x).symm)
    exact ⟨t,cut,eq ▸ law⟩
  have earlier {i f j k X Y} (r : M.IsRecursiveSequence I (φ.denote ρ) f i) (jk : M.mem j k)
      (jx : Rd_entry_d j X f) (ky : Rd_entry_d k Y f) : Ch_keep_d K X Y := by
    obtain ⟨t,cut,law⟩ := row r ky
    exact (law.2.2.2.1 j X ((cut.2 j X).mpr ⟨jk,jx⟩)).1
  have advance {j X} (jk : M.mem j κ) (ex : Bh_elem_d I ω H X)
      (small : Fsp_small_d I κ X) (base : Ch_keep_d K X₀ X) :
      ∃ Y, Bh_elem_d I ω H Y ∧ Fsp_small_d I κ Y ∧ Ch_keep_d K X Y ∧
        ∀ n e, Rd_entry_d j n s → M.mem n X → Rd_entry_d n e E → Ch_capture_d e Y := by
    obtain ⟨n,nκ,jn⟩ := sf.2.2 j jk
    by_cases hn : M.mem n X
    · obtain ⟨e,_,ne⟩ := ef.2.2 n nκ
      obtain ⟨f,_,nf⟩ := ff.2.2 n nκ
      obtain ⟨fn,se,good⟩ := table n e f ne nf
      obtain ⟨c,R,d,T',model,sub,elem⟩ := ex
      have inX i := base.1 _ (inside i)
      have ht := ZF.h_transitive_l I Z hered
      have eX := mh_function_value_mem_l Z hw ht model sub elem (inX 3) hn (fn0_of_function_l kp ef) ne
      have fX := mh_function_value_mem_l Z hw ht model sub elem (inX 4) hn (fn0_of_function_l kp ff) nf
      obtain ⟨Y,a,B,sy,ey,xy,smallY,cap,keep⟩ := fsp_capture_step_l zC hw regχ wχ hered model sub elem
        regκ wκ rank pow low skolem fn se good (inX 0) (inX 1) (inX 2) eX fX (inX 5) (inX 6) small
      refine ⟨Y,⟨c,R,a,B,model,sy,ey⟩,smallY,⟨xy,keep⟩,fun m b jm _ mb => ?_⟩
      have eq := sf.1.2 j m n jm jn
      subst m
      exact ef.1.2 n e b ne mb ▸ cap
    · exact ⟨X,ex,small,Ch_keep_d.refl_l K X,fun m _ jm hm _ => (hn (sf.1.2 j m n jm jn ▸ hm)).elim⟩
  have not_succ {i j} (lim : M.IsLimitOrdinal i) (h : M.SuccessorOf i j) : False := by
    obtain ⟨k,ki,jk⟩ := lim.2.2 j h.predecessor_mem
    rcases (h k).mp ki with kj | same
    · exact KP.mem_irrefl_d kp j ((lim.1.mem h.predecessor_mem).transitive k kj j jk)
    · exact KP.mem_irrefl_d kp j ((Z.1.eq_of_same_members k j same) ▸ jk)
  have step i f (hi : M.mem i θ) (r : M.IsRecursiveSequence I (φ.denote ρ) f i) : ∃ Y, φ.denote ρ f Y := by
    have prior j (ji : M.mem j i) : M.mem j κ := ((sθ i).mp hi).elim
      (fun iκ => limκ.1.transitive i iκ j ji) (fun same => Z.1.eq_of_same_members i κ same ▸ ji)
    rcases r.1.1.classify Z.1 with zero | ⟨j,oj,sj⟩ | lim
    · refine ⟨X₀,(read f X₀).mpr ⟨i,r.1.2.2,elem₀,Ch_keep_d.refl_l K X₀,fun _ => small₀,?_,?_⟩⟩
      · exact fun j X jx => (zero j ((r.1.2.2 j).mpr ⟨X,jx⟩)).elim
      · intro h
        obtain ⟨j,jh⟩ := h.2.1
        exact (zero j jh).elim
    · obtain ⟨X,jx⟩ := (r.1.2.2 j).mp sj.predecessor_mem
      obtain ⟨_,_,law⟩ := row r jx
      have jk := prior j sj.predecessor_mem
      obtain ⟨Y,ey,small,xy,cap⟩ := advance jk law.1 (law.2.2.1 jk) law.2.1
      refine ⟨Y,(read f Y).mpr ⟨i,r.1.2.2,ey,law.2.1.trans_l xy,fun _ => small,?_,fun h => (not_succ h sj).elim⟩⟩
      intro k W kw
      have ki := (r.1.2.2 k).mpr ⟨W,kw⟩
      refine ⟨((sj k).mp ki).elim (fun kj => (earlier r kj kw jx).trans_l xy) (fun same => ?_),?_⟩
      · have eq := Z.1.eq_of_same_members k j same
        subst k
        have eq := r.1.2.1.2 j W X kw jx
        subst W
        exact xy
      · intro sk n e kn nw ne
        have eq := sj.predecessor_eq Z.1 oj sk
        subst k
        have eq := r.1.2.1.2 j W X kw jx
        subst W
        exact cap n e kn nw ne
    · obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction Z I r.1.2.1 r.1.2.2
      obtain ⟨Y,union⟩ := KP.exists_union kp A
      have memY x : M.mem x Y ↔ ∃ j X, Rd_entry_d j X f ∧ M.mem x X := by
        refine (union x).trans ⟨?_,?_⟩
        · rintro ⟨X,hX,hx⟩
          obtain ⟨j,jx⟩ := (range X).mp hX
          exact ⟨j,X,jx,hx⟩
        · exact fun ⟨j,X,jx,hx⟩ => ⟨X,(range X).mpr ⟨j,jx⟩,hx⟩
      obtain ⟨j,ji⟩ := lim.2.1
      obtain ⟨X,jx⟩ := (r.1.2.2 j).mp ji
      obtain ⟨_,_,law⟩ := row r jx
      obtain ⟨c,R,d,T',model,_,_⟩ := law.1
      have stages W (hW : M.mem W A) : ∃ a B, Ssub_d I c a H R W B ∧ Selem_d I ω c a := by
        obtain ⟨k,kw⟩ := (range W).mp hW
        obtain ⟨_,_,p⟩ := row r kw
        obtain ⟨c',R',a,B,model',sub,elem⟩ := p.1
        obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 model' model
        exact ⟨a,B,sub,elem⟩
      have comparable {j k X W} (jx : Rd_entry_d j X f) (kw : Rd_entry_d k W f) :
          Ch_keep_d K X W ∨ Ch_keep_d K W X := by
        rcases r.1.1.wellOrder.linear.compare j ((r.1.2.2 j).mpr ⟨X,jx⟩) k ((r.1.2.2 k).mpr ⟨W,kw⟩)
          with eq | jk | kj
        · have eq := Z.1.eq_of_same_members j k eq
          subst k
          have eq := r.1.2.1.2 j X W jx kw
          subst W
          exact .inl (Ch_keep_d.refl_l K X)
        · exact .inl (earlier r jk jx kw)
        · exact .inr (earlier r kj kw jx)
      have directed X W (hX : M.mem X A) (hW : M.mem W A) :
          ∃ B, M.mem B A ∧ M.MemberSubset X B ∧ M.MemberSubset W B := by
        obtain ⟨j,jx⟩ := (range X).mp hX
        obtain ⟨k,kw⟩ := (range W).mp hW
        exact (comparable jx kw).elim (fun h => ⟨W,hW,h.1,fun _ h => h⟩) (fun h => ⟨X,hX,fun _ h => h,h.1⟩)
      obtain ⟨e,B,sub,elem⟩ := mh_elementary_union_l I Z hw model.1
        ⟨X,(range X).mpr ⟨j,jx⟩⟩ union directed stages
      have keep k W (kw : Rd_entry_d k W f) : Ch_keep_d K W Y := by
        refine ⟨fun x hx => (memY x).mpr ⟨k,W,kw,hx⟩,fun a aK aW x xa => ⟨?_,?_⟩⟩
        · intro hx
          obtain ⟨l,V,lv,xv⟩ := (memY x).mp hx
          exact (comparable kw lv).elim (fun h => (h.2 a aK aW x xa).mp xv) (fun h => h.1 x xv)
        · exact fun hx => (memY x).mpr ⟨k,W,kw,hx⟩
      refine ⟨Y,(read f Y).mpr ⟨i,r.1.2.2,⟨c,R,e,B,model,sub,elem⟩,law.2.1.trans_l (keep j X jx),?_,
        fun k W kw => ⟨keep k W kw,fun h => (not_succ lim h).elim⟩,fun _ x hx => (memY x).mp hx⟩⟩
      intro iκ
      have fA : M.IsSetFunctionFromTo I f i A := ⟨r.1.2.1,r.1.2.2,fun k ki => by
        obtain ⟨W,kw⟩ := (r.1.2.2 k).mp ki
        exact ⟨W,(range W).mpr ⟨k,kw⟩,kw⟩⟩
      have smallA := ZF.ordinal_image_bound_l I Z lim.1 (ZF.exists_inclusionInjection Z I (source := i) (fun _ h => h))
        fA (fun W hW => ((range W).mp hW).imp fun k kw => ⟨fA.input_mem_of_pairMember kw,kw⟩)
      exact ZFC.small_union_l I zC hw regκ wκ iκ smallA union (by
        intro W hW
        obtain ⟨k,kw⟩ := (range W).mp hW
        obtain ⟨_,_,p⟩ := row r kw
        exact p.2.2.1 (prior k (fA.input_mem_of_pairMember kw)))
  obtain ⟨f,r⟩ := ZFC.transfinite_dependent_choice_l I zC hw oθ φ ρ step
  obtain ⟨Y,ky⟩ := (r.1.2.2 κ).mp sθ.predecessor_mem
  obtain ⟨t,cut,law⟩ := row r ky
  refine ⟨Y,law.1,law.2.1,fun n e hn ne => ?_⟩
  obtain ⟨i,X,ix,hnX⟩ := law.2.2.2.2 limκ n hn
  have ⟨iκ,ix'⟩ := (cut.2 i X).mp ix
  have nκ := ef.input_mem_of_pairMember ne
  obtain ⟨j,jκ,ij,jn⟩ := visits n i nκ iκ
  have below {x} (hx : M.mem x κ) : M.mem x θ := (sθ x).mpr (.inl hx)
  obtain ⟨W,jw⟩ := (r.1.2.2 j).mp (below jκ)
  obtain ⟨k,ok,nk⟩ := KP.ordinal_successor_l kp (limκ.1.mem jκ)
  obtain ⟨l,lκ,jl⟩ := limκ.2.2 j jκ
  have kl : M.MemberSubset k l := fun x hx => ((nk x).mp hx).elim
    (fun xj => (limκ.1.mem lκ).transitive j jl x xj) (fun eq => (Z.1.eq_of_same_members x j eq).symm ▸ jl)
  have kκ := ordinal_down_l kp ok limκ.1 kl lκ
  obtain ⟨V,kv⟩ := (r.1.2.2 k).mp (below kκ)
  obtain ⟨_,seg,spec⟩ := row r kv
  have nW := (earlier r ij ix' jw).1 n hnX
  obtain ⟨b,be,bV,q,qb,hit⟩ := (spec.2.2.2.1 j W ((seg.2 j W).mpr ⟨nk.predecessor_mem,jw⟩)).2 nk n e jn nW ne
  obtain ⟨h,_,nh⟩ := ff.2.2 n nκ
  have bK := (table n e h ne nh).2.1 b be
  obtain ⟨c,R,d,T',model,sub,elem⟩ := spec.1
  obtain ⟨B,bB,ub⟩ := mh_union_l zC hw regχ wχ hered model sub elem bV
  have keep := earlier r kκ kv ky
  exact ⟨b,be,keep.1 b bV,q,qb,fun x hx => keep.1 x (hit.1 x hx),hit.2.1,fun z hz x hx hY =>
    hit.2.2 z hz x hx ((keep.2 B (ft_support_mem_l I Z rank bK ub) bB x ((ub x).mpr ⟨z,hz,hx⟩)).mp hY)⟩

end YesMetaZFC.SetTheory.Stationary
