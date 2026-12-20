import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateBatch

/-! # 第一条链的同步预留

用 A 到 μ 的单射分派种子。第 i 步先看此前的并壳，为其全部参数三元组
预留下降反证的目标坐标，同时越过高共尾度序数上的旧迹，最后才取新壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ X A T D K f R L H : M.Domain}

variable (l : M.Models KP) in
private set_predicate Dj_chain_step_d / dj_chain_step_m (ω μ X A T K f R Y) in M using l,l.1,(kp_pair_l l) :=
  ⟪Y ⊆ X ∧ Fc_below_d(ω,μ,Y) ∧ Fc_closed_d(ω,T,K,Y) ∧
    (∀ x, Fc_seen_d(R,x) → x ∈ Y) ∧
    (∀ i, Formula.satisfies_isSequenceOfLength_iff(R,i) → ∀ x ∈ A, rd_entry0_sat_l(x,i,f) → x ∈ Y) ∧
    (∀ a, Fc_seen_d(R,a) → Fc_high_d(μ,a) → ∃ b ∈ Y, Fc_above_d(R,a,b)) ∧
    ∃ P, (∀ x, x ∈ P ↔ Fc_seen_d(R,x)) ∧ Dj_gap_batch_d(ω,μ,P,Y)⟫

/-- 给并壳保留整条链。任一真前缀所需的目标坐标均已逐点进入并壳。 -/
structure Dj_filtration_d (l : M.Models KP) (ω μ R L H : M.Domain) : Prop extends
    Lr_chain_d l ω μ R L H where
  reserve : ∀ ⦃i P⦄, M.mem i μ → Lr_prefix_d R i P → Dj_gap_batch_d l ω μ P H

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (tr : M.TransitiveSet X) (ax : M.MemberSubset A X) (schedule : M.IsSetInjectionFromTo I f A μ)
  (fn : M.IsSetFunctionFromTo I K D X) (tm : M.CardinalLessOrEqual I T ω)
variable (lines : ∀ ⦃τ g⦄, M.mem τ X → Fn0_d ω τ g → M.mem g X)
include hw wm reg tr ax schedule fn tm lines

private theoremₛ dj_chain_step_l {i} (im : M.mem i μ) (seq : M.IsSequenceOfLength I R i)
    (rows : ∀ ⦃j Y⦄, Rd_entry_d j Y R → M.MemberSubset Y X ∧ Fc_below_d I ω μ Y) :
    ∃ Y, Dj_chain_step_d k ω μ X A T K f R Y := by
  obtain_dep ⟨_,P,_,_,px,⟨ν,vm,inf,pm⟩,seen⟩ := ZFC.fc_small_prefix_l I C hw wm reg im seq rows
  obtain_dep ⟨S,sx,sm,up⟩ := fc_upper_l I C inf tr px pm seen
  obtain_dep ⟨O,ox,om,batch⟩ := dj_gap_batch_l C tr px hw lines inf pm μ
  obtainₛ B,add := ⟪P ∪ S⟫
  obtainₛ U,put := ⟪B ∪ O⟫
  have um := ZF.infinite_union_two_l I Z hw inf (ZF.infinite_union_two_l I Z hw inf pm sm add) om put
  have ux : M.MemberSubset U X := fun x xu =>
    ((put x).mp xu).elim (fun xb => ((add x).mp xb).elim (px x) (sx x)) (ox x)
  have seed : ∃ V, M.MemberSubset U V ∧ M.MemberSubset V X ∧ M.CardinalLessOrEqual I V ν ∧
      ∀ x, M.mem x A → Rd_entry_d x i f → M.mem x V := by
    by_cases h : ∃ x, M.mem x A ∧ Rd_entry_d x i f
    · obtain_dep ⟨x,xa,xi⟩ := h
      obtainₛ V,ins := ⟪U ∪ {x}⟫
      exact ⟨V,fun z hz => (ins z).mpr (.inl hz),fun z hz =>
        ((ins z).mp hz).elim (ux z) (fun e => e.symm ▸ ax x xa),ZF.infinite_insert_l I Z hw inf um ins,
        fun y _ yi => (ins y).mpr (.inr (schedule.2 y x i yi xi))⟩
    · exact ⟨U,fun _ h => h,ux,um,fun x xa xi => (h ⟨x,xa,xi⟩).elim⟩
  obtain_dep ⟨V,uv,vx,vs,place⟩ := seed
  obtain_dep ⟨Y,vy,yx,ym,cl⟩ := ZFC.fc_small_hull_l I C hw fn tm vx ⟨ν,vm,inf,vs⟩
  have by' : M.MemberSubset B Y := fun x h => vy x (uv x ((put x).mpr (.inl h)))
  refine ⟨Y,yx,ym,cl,fun x h => by' x ((add x).mpr (.inl ((seen x).mpr h))),?_,?_,P,seen,?_⟩
  · intro j sj x xa xj
    exact vy x (place x xa (Structure.IsSequenceOfLength.length_eq Z.1 sj seq ▸ xj))
  · intro a sa high
    have hv : Fc_high_d I ν a := by
      intro E ea size
      obtain_dep ⟨_,ei⟩ := size
      obtainₛ _,inc := ⟪ν ↪ μ⟫ using I via (reg.isCardinal.1.transitive ν vm)
      exact high E ea (ZF.exists_compositionInjection Z I ei inc)
    obtain_dep ⟨b,bs,bb⟩ := up a sa hv
    exact ⟨b,by' b ((add b).mpr (.inr bs)),bb⟩
  · intro A' j inv τ tp Q qp N np
    obtain_dep ⟨C',res,co⟩ := batch A' j inv τ tp Q qp N np
    exact ⟨C',res,fun x h => vy x (uv x ((put x).mpr (.inr (co x h))))⟩

/-- 长 μ 的第一条链。连续阶段由严格更早各行之并读出，故第 i 行可立即
处理该并的逆坍塌。 -/
theoremₛ dj_first_chain_l :
    ∃ H R L, M.MemberSubset A H ∧ M.MemberSubset H X ∧ M.CardinalLessOrEqual I H μ ∧
      Fc_closed_d I ω T K H ∧ Dj_filtration_d k ω μ R L H ∧
      ∀ a, M.mem a H → Fc_high_d I μ a → Fc_countable_trace_d I ω a H := by
  let φ : BinarySchema 7 := ⟨closedₛ dj_chain_step_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [f,K,T,A,X,μ,ω].get i,fun _ => X⟩
  have sat s Y : φ.denote ρ s Y ↔ Dj_chain_step_d k ω μ X A T K f s Y := readₛ dj_chain_step_sat_l k ..
  have read {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : Rd_entry_d j Y R) :
      ∃ S, M.IsRestrictionOf I S R j ∧ Dj_chain_step_d k ω μ X A T K f S Y := by
    obtain_dep ⟨S,sr,h⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨Y,jy⟩) Y jy
    exact ⟨S,sr,(sat S Y).mp h⟩
  have rows {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : Rd_entry_d j Y R) :
      M.MemberSubset Y X ∧ Fc_below_d I ω μ Y :=
    (read seq jy).elim fun _ h => ⟨h.2.1,h.2.2.1⟩
  have om := reg.isCardinal.1
  obtain_dep ⟨R,rs⟩ := ZFC.transfinite_dependent_choice_l I C hw om φ ρ (by
    intro i R im seq
    exact (dj_chain_step_l C hw wm reg tr ax schedule fn tm lines im seq.1
      (fun _ _ h => rows seq h)).imp fun Y h => (sat R Y).mpr h)
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (om.transitive ω wm)⟩
  obtain_dep ⟨L,H,ran,un,hx,hm,seen⟩ := fc_prefix_l I C hw inf (fun _ h => h) rs.1
    (fun _ _ h => ⟨(rows rs h).1,(rows rs h).2.bound_l I Z om⟩)
  refine ⟨H,R,L,?_,hx,hm,?_,⟨⟨rs.1,ran,seen,fun _ _ h => (rows rs h).2⟩,?_⟩,?_⟩
  · intro x xa
    obtain_dep ⟨i,im,xi⟩ := schedule.1.2.2 x xa
    obtain_dep ⟨Y,iy⟩ := (rs.1.2.2 i).mp im
    obtain_dep ⟨_,sr,h⟩ := read rs iy
    exact (seen x).mpr ⟨i,Y,iy,h.2.2.2.2.1 i (rs.1.restriction im sr) x xa xi⟩
  · apply ZF.fc_chain_closed_l I Z hw om ⟨ω,wm⟩ rs.1 ran un
    · intro i j B Y ij ib jy x xb
      obtain_dep ⟨_,sr,h⟩ := read rs jy
      exact h.2.2.2.1 x ⟨i,B,(sr.2 i B).mpr ⟨ij,ib⟩,xb⟩
    · intro i Y iy
      exact (read rs iy).elim fun _ h => h.2.2.2.1
  · intro i P im part
    obtain_dep ⟨Y,iy⟩ := (rs.1.2.2 i).mp im
    obtain_dep ⟨S,sr,_,_,_,_,_,_,U,prev,batch⟩ := read rs iy
    have eq := Z.1.eq_of_same_members U P fun x => by
      refine (prev x).trans (Iff.trans ?_ (part x).symm)
      constructor
      · rintro ⟨j,B,jb,xb⟩
        exact ⟨j,((sr.2 j B).mp jb).1,B,((sr.2 j B).mp jb).2,xb⟩
      · rintro ⟨j,ji,B,jb,xb⟩
        exact ⟨j,B,(sr.2 j B).mpr ⟨ji,jb⟩,xb⟩
    subst U
    intro B j inv τ tp Q qp N np
    obtain_dep ⟨O,res,oy⟩ := batch B j inv τ tp Q qp N np
    exact ⟨O,res,fun x h => (seen x).mpr ⟨i,Y,iy,oy x h⟩⟩
  · apply ZFC.fc_seen_trace_l I C hw reg wm rs.1 seen
    intro i Y iy
    obtain_dep ⟨S,sr,h⟩ := read rs iy
    exact ⟨S,sr,h.2.2.2.2.2.1⟩

def Dj_prepared_d (l : M.Models KP) (ω μ B j : M.Domain) : Prop :=
  ∃ H R L, M.IsSetBijectionFromTo (kp_pair_l l) j B H ∧ Dj_filtration_d l ω μ R L H

omit wm reg tr ax schedule fn tm lines in
/-- 不可数正则大小时，把预留链与反射图同时交付。其余大小仍保留原有的
高共尾度迹与参数覆盖结论。 -/
theoremₛ dj_reflection_hull_l (inf : M.IsInfiniteCardinal I ω μ) (Φ : List Lr_formula)
    (size : M.CardinalLessOrEqual I A μ) (sub : M.MemberSubset ω A) (wa : M.mem ω A) :
    ∃ B j, Lr_map_d k ω B j Φ ∧ M.CardinalLessOrEqual I B μ ∧ Lr_trace_d k ω μ j ∧
      (M.mem ω μ → M.IsRegularCardinal I μ → Dj_prepared_d k ω μ B j) ∧
      ∀ y, M.mem y A → ∃ x, M.mem x B ∧ Rd_entry_d x y j := by
  by_cases ok : M.mem ω μ ∧ M.IsRegularCardinal I μ
  · obtain_dep ⟨δ,V,rank,lim,wd,hh,av,refl⟩ := ZFC.lr_hereditary_l C hw Φ A
    have tv := v_transitive_l I rank
    obtain_dep ⟨d,S,dst⟩ := smdl_membership_l I Z ⟨A,av⟩
    obtain_dep ⟨T,D,F,sm,fn,elem⟩ := ZFC.lr_skolem_l C hw dst
    obtain_dep ⟨f,fi⟩ := size
    have store {τ g} (t : M.mem τ V) (f : Fn0_d ω τ g) : M.mem g V := by
      obtainₛ Q,sq := ⟪ω ×ₖ τ⟫
      have qv := ZF.v_product_mem_l I Z rank lim (ZF.v_ordinal_mem_l I Z rank wd) t sq
      exact v_subset_mem_l I rank qv fun p pg => (sq p).mpr (f.1 p pg)
    obtain_dep ⟨H,R,L,ah,hv,⟨g,gi⟩,cl,chain,trace⟩ :=
      dj_first_chain_l C hw ok.1 ok.2 tv (tv A av) fi fn sm @store
    obtain_dep ⟨b,Q,sy,he⟩ := elem H hv cl
    obtain_dep ⟨B,j,map,bij,mem⟩ := ZFC.lr_map_of_hull_l C hw lim wd hh tv dst sy he refl
      (fun x hx => ah x (sub x hx)) (ah ω wa)
    exact ⟨B,j,map,ZF.exists_compositionInjection Z I bij.1 gi,
      ZF.lr_trace_l Z hw map.trans bij mem (fun _ => trace),fun _ _ => ⟨H,R,L,bij,chain⟩,
      fun y hy => bij.2 y (ah y hy)⟩
  · obtain_dep ⟨B,j,h,sm,trace,cover⟩ := ZFC.lr_small_model_l C hw inf Φ size sub wa
    exact ⟨B,j,h,sm,trace,fun wm reg => (ok ⟨wm,reg⟩).elim,cover⟩

end YesMetaZFC.SetTheory.InnerModel
