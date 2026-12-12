import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 模型内部的滤子延拓与 ω 尾滤子 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (E : Extensional M)

private set_predicate Uf_upper_d / uf_upper_m (D F s G) in M using I :=
  ⟪filter_sat_d(D,G) ∧ Proper_d(G) ∧ F ⊆ G ∧
    (∀ i H, Formula.satisfies_orderedPairMem_iff(i,H,s) → H ⊆ G)⟫

private set_predicate Uf_stage_d / uf_stage_m (D F e s G) in M using I,E :=
  ⟪uf_upper_sat_l(D,F,s,G) ∧
    (∀ i X, Formula.satisfies_isSequenceOfLength_iff(s,i) →
      Formula.satisfies_orderedPairMem_iff(i,X,e) →
      (∃ H, uf_upper_sat_l(D,F,s,H) ∧ X ∈ H) → X ∈ G)⟫

/-- 按幂集的序数枚举延拓滤子。若本步的集合能加入某个适当扩张，就要求加入。 -/
theorem uf_extend_l (Z : M.Models ZFC) {ω D F : M.Domain} (hw : M.IsOmega ω)
    (hF : IsFilter_d (ℳ := M) D F) (pF : Proper_d (ℳ := M) F) :
    ∃ U, Maximal_d (ℳ := M) D U ∧ M.MemberSubset F U := by
  classical
  let S := ZFC.models_zf_l Z
  let K := ZF.modelsKP S
  let I := kp_pair_l K
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet S D
  obtain_dep ⟨α,e,ord,ef,eo⟩ := ZFC.ordinal_enum_l Z I P
  let ρ : Env M 3 := ⟨fun i => [D,F,e].get i,fun _ => D⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ uf_stage_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have read s G : ψ.denote ρ s G ↔ Uf_stage_d I D F e s G := readₛ uf_stage_sat_l I Z.1 ..
  have restricted {s t i : M.Domain} (hs : M.IsTransfiniteSequence I s)
      (hi : M.IsOrdinal i) (r : M.IsRestrictionOf I t s i)
      (sub : ∀ j, M.mem j i → ∃ x, M.PairMember I j x s) : M.IsSequenceOfLength I t i := by
    obtain_dep ⟨a,ha⟩ := hs
    refine ⟨hi,⟨r.1,fun j x y jx jy => ha.2.1.2 j x y ((r.2 j x).mp jx).2 ((r.2 j y).mp jy).2⟩,?_⟩
    exact fun j => ⟨fun hj => (sub j hj).imp fun x jx => (r.2 j x).mpr ⟨hj,jx⟩,
      fun ⟨x,jx⟩ => ((r.2 j x).mp jx).1⟩
  have union {γ s : M.Domain} (hs : M.IsRecursiveSequence I (ψ.denote ρ) s γ) :
      ∃ G, Uf_upper_d I D F s G ∧ ∀ x, M.mem x G ↔
        M.mem x F ∨ ∃ i H, M.PairMember I i H s ∧ M.mem x H := by
    obtain_dep ⟨R,hR⟩ := ZF.exists_range_of_setFunction S I hs.1.2.1 hs.1.2.2
    obtain_dep ⟨B,hB⟩ := KP.exists_union K R
    obtain_dep ⟨G,hG⟩ := KP.exists_unionOfTwo K F B
    have entry x : M.mem x G ↔ M.mem x F ∨ ∃ i H, M.PairMember I i H s ∧ M.mem x H :=
      (hG x).trans (or_congr Iff.rfl ((hB x).trans
        ⟨fun ⟨H,hH,h⟩ => ((hR H).mp hH).elim fun i p => ⟨i,H,p,h⟩,
          fun ⟨i,H,p,h⟩ => ⟨H,(hR H).mpr ⟨i,p⟩,h⟩⟩))
    have stage {i H} (p : M.PairMember I i H s) : ∃ t, M.IsRestrictionOf I t s i ∧
        Uf_upper_d I D F t H :=
      (hs.2 i ((hs.1.2.2 i).mpr ⟨H,p⟩) H p).imp fun t ⟨rt,h⟩ => ⟨rt,((read t H).mp h).1⟩
    have keep {i H j A} (ih : M.PairMember I i H s) (ja : M.PairMember I j A s) (lt : M.mem j i) :
        M.MemberSubset A H := by
      obtain_dep ⟨t,rt,h⟩ := stage ih
      exact h.2.2.2 j A ((rt.2 j A).mpr ⟨lt,ja⟩)
    have one x (hx : M.mem x G) : ∃ H, IsFilter_d (ℳ := M) D H ∧ Proper_d (ℳ := M) H ∧
        M.MemberSubset H G ∧ M.mem x H := by
      rcases (entry x).mp hx with xF | ⟨i,H,ih,xH⟩
      · exact ⟨F,hF,pF,fun y hy => (entry y).mpr (.inl hy),xF⟩
      · obtain_dep ⟨_,_,h⟩ := stage ih
        exact ⟨H,h.1,h.2.1,fun y hy => (entry y).mpr (.inr ⟨i,H,ih,hy⟩),xH⟩
    have meet x y (hx : M.mem x G) (hy : M.mem y G) :
        ∃ a, M.mem a G ∧ M.MemberSubset a x ∧ M.MemberSubset a y := by
      have use {H} (h : IsFilter_d (ℳ := M) D H) (sub : M.MemberSubset H G)
          (xH : M.mem x H) (yH : M.mem y H) :
          ∃ a, M.mem a G ∧ M.MemberSubset a x ∧ M.MemberSubset a y := by
        obtain_dep ⟨a,ha,ax,ay⟩ := h.2.2.2 x y xH yH
        exact ⟨a,sub a ha,ax,ay⟩
      rcases (entry x).mp hx with xF | ⟨i,A,ia,xA⟩ <;>
        rcases (entry y).mp hy with yF | ⟨j,B,jb,yB⟩
      · exact use hF (fun a ha => (entry a).mpr (.inl ha)) xF yF
      · obtain_dep ⟨_,_,h⟩ := stage jb
        exact use h.1 (fun a ha => (entry a).mpr (.inr ⟨j,B,jb,ha⟩)) (h.2.2.1 x xF) yB
      · obtain_dep ⟨_,_,h⟩ := stage ia
        exact use h.1 (fun a ha => (entry a).mpr (.inr ⟨i,A,ia,ha⟩)) xA (h.2.2.1 y yF)
      · have hA := (stage ia).elim fun _ h => h.2.1
        have hB := (stage jb).elim fun _ h => h.2.1
        have aG : M.MemberSubset A G := fun a ha => (entry a).mpr (.inr ⟨i,A,ia,ha⟩)
        have bG : M.MemberSubset B G := fun b hb => (entry b).mpr (.inr ⟨j,B,jb,hb⟩)
        rcases hs.1.1.wellOrder.linear.compare i ((hs.1.2.2 i).mpr ⟨A,ia⟩)
          j ((hs.1.2.2 j).mpr ⟨B,jb⟩) with eq | lt | lt
        · have ij := Z.1.eq_of_same_members i j eq
          exact use hB bG (hs.1.2.1.2 j A B (ij ▸ ia) jb ▸ xA) yB
        · balance [use, (keep jb ia lt x xA)]
        · balance [use, (keep ia jb lt y yB)]
    have filt : IsFilter_d (ℳ := M) D G := by
      refine ⟨fun x hx => ?_,(entry D).mpr (.inl hF.2.1),fun x y hx xy yD => ?_,meet⟩
      · obtain_dep ⟨_,hf,_,_,hx⟩ := one x hx
        exact hf.1 x hx
      · obtain_dep ⟨_,hf,_,sub,hx⟩ := one x hx
        balance [sub, hf.2.2.1]
    exact ⟨G,⟨filt,fun x hx => (one x hx).elim fun _ h => h.2.1 x h.2.2.2,
      fun x hx => (entry x).mpr (.inl hx),
      fun i H ih x hx => (entry x).mpr (.inr ⟨i,H,ih,hx⟩)⟩,entry⟩
  have step i s (hi : M.mem i α) (hs : M.IsRecursiveSequence I (ψ.denote ρ) s i) :
      ∃ y, ψ.denote ρ s y := by
    obtain_dep ⟨X,_,ex⟩ := ef.2.2 i hi
    have same j Y (h : M.IsSequenceOfLength I s j) (jy : M.PairMember I j Y e) : Y = X := by
      have eq : j = i := Z.1.eq_of_same_members _ _ (fun n => (h.2.2 n).trans (hs.1.2.2 n).symm)
      exact ef.1.2 i Y X (eq ▸ jy) ex
    by_cases h : ∃ H, Uf_upper_d I D F s H ∧ M.mem X H
    · obtain_dep ⟨H,hH,xH⟩ := h
      exact ⟨H,(read _ _).mpr ⟨hH,fun j Y hj jy _ => (same j Y hj jy).symm ▸ xH⟩⟩
    · obtain_dep ⟨H,hH,_⟩ := union hs
      exact ⟨H,(read _ _).mpr ⟨hH,fun j Y hj jy near => (h ((same j Y hj jy) ▸ near)).elim⟩⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l I Z hw ord ψ ρ step
  obtain_dep ⟨U,hU,_⟩ := union hs
  refine ⟨U,⟨hU.1,hU.2.1,?_⟩,hU.2.2.1⟩
  intro G hG pG uG X xG
  obtain_dep ⟨i,hi,ix⟩ := eo X ((hP X).mpr (hG.1 X xG))
  obtain_dep ⟨H,iH⟩ := (hs.1.2.2 i).mp hi
  obtain_dep ⟨t,rt,run⟩ := hs.2 i hi H iH
  have length := restricted ⟨α,hs.1⟩ (ord.mem hi) rt
    (fun j hj => (hs.1.2.2 j).mp (ord.transitive i hi j hj))
  have upper : Uf_upper_d I D F t G :=
    ⟨hG,pG,fun x hx => uG x (hU.2.2.1 x hx),
      fun j A ja x hx => uG x (hU.2.2.2 j A ((rt.2 j A).mp ja).2 x hx)⟩
  exact hU.2.2.2 i H iH X (((read t H).mp run).2 i X length ix ⟨G,upper,xG⟩)

private set_predicate Uf_tail_d / uf_tail_m (ω A) in M :=
  ⟪∃ n ∈ ω, ∀ k ∈ ω, n ∈ k → k ∈ A⟫

/-- 含自然数尾段的集合组成内部真滤子。 -/
theorem uf_tail_filter_l (S : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ F, IsFilter_d (ℳ := M) ω F ∧ Proper_d (ℳ := M) F ∧
      ∀ A, M.mem A F ↔ M.MemberSubset A ω ∧ ∃ n, M.mem n ω ∧ ∀ k, M.mem k ω → M.mem n k → M.mem k A := by
  let K := ZF.modelsKP S
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet S ω
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let ψ : UnarySchema 1 := {code := closedₛ uf_tail_m (.bound 1) .newest}
  obtain_dep ⟨F,hF⟩ := ZF.separation_exists_d S ψ ρ P
  have read A : M.mem A F ↔ M.MemberSubset A ω ∧ Uf_tail_d ω A :=
    (hF A).trans (and_congr (hP A) (readₛ uf_tail_sat_l ..))
  have base : IsFilter_d (ℳ := M) ω F := by
    refine ⟨fun A h => ((read A).mp h).1,?_,?_,?_⟩
    · obtain_dep ⟨n,_,hn⟩ := hw.1.1
      exact (read _).mpr ⟨fun _ h => h,n,hn,fun _ h _ => h⟩
    · intro A B aF sub bω
      obtain_dep ⟨_,n,hn,tail⟩ := (read A).mp aF
      exact (read B).mpr ⟨bω,n,hn,fun k hk lt => sub k (tail k hk lt)⟩
    · intro A B aF bF
      obtain_dep ⟨aω,n,hn,ta⟩ := (read A).mp aF
      obtain_dep ⟨_,m,hm,tb⟩ := (read B).mp bF
      obtain_dep ⟨C,hC⟩ := KP.intersection_exists_d K A B
      let O := hw.isOrdinal K
      have tail : Uf_tail_d ω C := by
        rcases O.wellOrder.linear.compare n hn m hm with eq | lt | lt
        · have nm := S.1.eq_of_same_members n m eq
          exact ⟨n,hn,fun k hk nk => (hC k).mpr ⟨ta k hk nk,tb k hk (nm ▸ nk)⟩⟩
        · exact ⟨m,hm,fun k hk mk => (hC k).mpr ⟨ta k hk (O.wellOrder.linear.trans n hn m hm k hk lt mk),tb k hk mk⟩⟩
        · exact ⟨n,hn,fun k hk nk => (hC k).mpr ⟨ta k hk nk,tb k hk (O.wellOrder.linear.trans m hm n hn k hk lt nk)⟩⟩
      exact ⟨C,(read C).mpr ⟨fun k hk => aω k ((hC k).mp hk).1,tail⟩,
        fun k hk => ((hC k).mp hk).1,fun k hk => ((hC k).mp hk).2⟩
  have proper : Proper_d (ℳ := M) F := by
    intro A aF
    obtain_dep ⟨_,n,hn,t⟩ := (read A).mp aF
    obtain_dep ⟨k,s,hk⟩ := hw.1.2 n hn
    exact ⟨k,t k hk s.predecessor_mem⟩
  exact ⟨F,base,proper,read⟩

/-- ω 上所有含尾段的集合有一个共同的内部超滤子扩张。 -/
theorem uf_omega_l (Z : M.Models ZFC) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ U, Maximal_d (ℳ := M) ω U ∧
      ∀ A, M.MemberSubset A ω → (∃ n, M.mem n ω ∧ ∀ k, M.mem k ω → M.mem n k → M.mem k A) → M.mem A U := by
  obtain_dep ⟨_,base,proper,read⟩ := uf_tail_filter_l (ZFC.models_zf_l Z) hw
  obtain_dep ⟨U,hU,h⟩ := uf_extend_l Z hw base proper
  exact ⟨U,hU,fun A sub t => h A ((read A).mpr ⟨sub,t⟩)⟩

end YesMetaZFC.SetTheory.FilterZF
