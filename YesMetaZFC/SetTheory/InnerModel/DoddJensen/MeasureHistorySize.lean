import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClubTrace
import YesMetaZFC.SetTheory.Card.RegularSmallUnion
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.SmallBound

/-! # 基数处的单测度迭代

后继是原函数族的商，极限是各阶段投影值域的并。正则基数以下的小性归纳
先给出局部界，随后用后继基数逼近任意大基数，得到共同固定点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

theoremₛ Dj_history_d.map_unique_l {k : M.Models KP} {D X U α L Q G K V i j f g : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (left : It_map_d G i j f) (right : It_map_d G i j g) : f = g := by
  obtain_dep ⟨r,hr,rf⟩ := left
  obtain_dep ⟨s,hs,sg⟩ := right
  exact h.diagram.map_function.2 r f g rf (kpair_unique_l M k.1 hs hr ▸ sg)

private theoremₛ Dj_succ_d.size_le_l (Z : M.Models ZFC) {D X U b Y V j}
    (s : Dj_succ_d D X U b Y V j) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) Y X := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨R,G,c,p,C,T,F,raw,iso,_,_,_,_⟩ := s
  have m := ((rp_model0_iff_l k).mp raw.2.2.2).map
  obtainₛ a, fn, graph := ⟪F ∘ p⟫ via m.projection, (fn0_function_l k iso.function)
  obtain_dep ⟨q,hq⟩ := ZFC.surjection_bound_l I Z fn (fun y hy => by
    obtain_dep ⟨x,_,xy⟩ := iso.onto y hy
    have xC := (iso.function.bound_l xy).1
    obtain_dep ⟨u,ux⟩ := (m.range x).mp xC
    have uG := m.projection.input_mem_of_pairMember ux
    exact ⟨u,uG,(graph u y).mpr ⟨uG,x,ux,xy⟩⟩)
  obtainₛ r, hr := ⟪G ↪ X⟫ using I via (fun u hu => ((raw.2.2.1 u).mp hu).1)
  balance [ZF.exists_compositionInjection]

variable (k : M.Models KP) in
private set_predicate Dj_range_d / dj_range_m (G j i T) in M using k, (kp_pair_l k) :=
  ⟪∃ f, It_map_d(G,i,j,f) ∧ Formula.satisfies_isRange_iff(T,f)⟫

private theoremₛ Dj_history_d.limit_small_l (Z)
    {ω κ D X U α L Q G K V j b Y W c R}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (h : Dj_history_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U α L Q G K V)
    (lim : M.IsLimitOrdinal j) (jκ : M.mem j κ) (sj : Dj_at_d Q K V j b Y W c R)
    (small : ∀ i, M.mem i j → ∀ a A B d S, Dj_at_d Q K V i a A B d S →
      ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) A μ) :
    ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) Y μ := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have hj := (h.index_domain j).mpr ⟨b,sj.1⟩
  have sub := h.diagram.order.ordinal.transitive j hj
  let τ : Env M 2 := ⟨fun i => [G,j].get i,fun _ => j⟩
  let φ : BinarySchema 2 := { code := closedₛ dj_range_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat i T : φ.denote τ i T ↔ Dj_range_d k G j i T := readₛ dj_range_sat_l k (hExt := z.1) ..
  obtain_dep ⟨_,f,fn,read⟩ := ZFC.collect_choice_l I Z φ τ j (fun i hi => by
    obtain_dep ⟨g,ig⟩ := h.map_l (sub i hi) hj (.inr hi)
    obtain_dep ⟨a,A,B,d,S,si⟩ := h.at_l (sub i hi)
    have fg := h.arrow_function_l ig si sj
    obtainₛ T, sT := ⟪ranₛ(g)⟫
    exact ⟨T,(sat i T).mpr ⟨g,ig,sT⟩⟩)
  obtainₛ P, rP := ⟪ranₛ(f)⟫
  have fp : M.IsSetFunctionFromTo I f j P := ⟨fn.1,fn.2.1,fun i hi => (fn.2.2 i hi).imp
    fun T ht => ⟨(rP T).mpr ⟨i,ht.2⟩,ht.2⟩⟩
  have sizeP := ZFC.surjection_bound_l I Z fp (fun T hT => ((rP T).mp hT).imp
    fun i it => ⟨fp.input_mem_of_pairMember it,it⟩)
  obtainₛ A, uA := ⟪⋃P⟫
  obtain_dep ⟨ν,νκ,sizeA⟩ := ZFC.regular_small_union_l I Z hw wκ reg jκ sizeP uA (fun T hT => by
    obtain_dep ⟨i,it⟩ := (rP T).mp hT
    have hi := fp.input_mem_of_pairMember it
    obtain_dep ⟨g,ig,rT⟩ := (sat i T).mp (read i T it)
    obtain_dep ⟨a,B,N,d,S,si⟩ := h.at_l (sub i hi)
    obtain_dep ⟨μ,μκ,sizeB⟩ := small i hi a B N d S si
    have fg := h.arrow_function_l ig si sj
    have gt : M.IsSetFunctionFromTo I g B T := ⟨fg.1,fg.2.1,fun x hx => (fg.2.2 x hx).imp
      fun y hy => ⟨(rT y).mpr ⟨x,hy.2⟩,hy.2⟩⟩
    obtain_dep ⟨v,hv⟩ := ZFC.surjection_bound_l I Z gt (fun y hy => ((rT y).mp hy).imp
      fun x xy => ⟨gt.input_mem_of_pairMember xy,xy⟩)
    obtain_dep ⟨w,hw'⟩ := sizeB
    exact ⟨μ,μκ,ZF.exists_compositionInjection z I hv hw'⟩)
  obtain_dep ⟨l,q,g,a,u,H,pref,access,_,legs⟩ := h.limit_access_l z hj lim sj
  obtain_dep ⟨i,hi⟩ := lim.2.1
  obtain_dep ⟨e,ie⟩ := h.map_l (sub i hi) hj (.inr hi)
  obtain_dep ⟨d,B,V',c',S,si⟩ := h.at_l (sub i hi)
  obtain_dep ⟨_,T,src⟩ := h.stages i d B V' c' S si
  let s : Dj_lim_node_m I q H := ⟨i,c',B,T,S,e,
    (pref.2.2.1.2 i c').mpr ⟨hi,si.2.2.1⟩,(legs i e).mpr ⟨hi,ie⟩,src.2⟩
  have cover : M.MemberSubset Y A := by
    intro y hy
    obtain_dep ⟨t,_,x,_,_,_,xy⟩ := access.lift s y hy
    have ⟨ht,tj⟩ := (legs t.index t.map).mp t.map_in
    obtain_dep ⟨B',bp,tb⟩ := fp.2.2 t.index ht
    obtain_dep ⟨g,tg,rB⟩ := (sat t.index B').mp (read t.index B' tb)
    exact (uA y).mpr ⟨B',bp,(rB y).mpr ⟨x,h.map_unique_l tj tg ▸ xy⟩⟩
  obtainₛ v, hv := ⟪Y ↪ A⟫ using I via cover
  obtain_dep ⟨w,hw'⟩ := sizeA
  exact ⟨ν,νκ,ZF.exists_compositionInjection z I hv hw'⟩

variable (k : M.Models KP) in
private set_predicate Dj_small_d / dj_small_m (κ Q i) in M using k, k.1, (kp_pair_l k) :=
  ⟪i ∈ κ → ∀ c Y R, rd_entry0_sat_l(i,c,Q) → Smdl0_d(c,Y,R) →
    ∃ μ ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(Y,μ)⟫

/-- 每个严格早于正则比较阶段的载体仍小于该正则基数。 -/
theoremₛ Dj_history_d.small_stage_l (Z)
    {ω κ D X U α L Q G K V i a Y W c R μ} (hw wκ reg)
    (μκ : M.mem μ κ) (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) X μ)
    (h)
    (iκ : M.mem i κ) (si : Dj_at_d Q K V i a Y W c R) :
    ∃ ν, M.mem ν κ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) Y ν := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let φ : UnarySchema 2 := { code := closedₛ[dj_small_m_freeClosed _ _ _ rfl rfl rfl]
    (dj_small_m (.bound 1) (.bound 2) .newest) }
  let τ : Env M 2 := ⟨fun i => [κ,Q].get i,fun _ => κ⟩
  have sat j : φ.denote τ j ↔ Dj_small_d k κ Q j := readₛ dj_small_sat_l k ..
  refine (sat i).mp (ZF.mem_ind_l M z I φ τ ?_ i) iκ c Y R si.2.2.1 si.2.2.2
  intro j ih
  apply (sat j).mpr
  intro jκ d B S jd sm
  obtain_dep ⟨b,N,_,sj,_,_⟩ := h.measured_l jd ((smdl0_iff_l k).mp sm)
  rcases js_ordinal_cases_l z.1 (reg.isCardinal.1.mem jκ) with zero | ⟨t,tj,sc⟩ | lim
  · exact ⟨μ,μκ,(h.root j b B N d S zero sj).2.1.symm ▸ size⟩
  · have hj := (h.index_domain j).mpr ⟨b,sj.1⟩
    obtain_dep ⟨e,A,U',d',S',st⟩ := h.at_l (h.diagram.order.ordinal.transitive j hj t tj)
    obtain_dep ⟨g,_,next⟩ := h.successor t j e A U' d' S' b B N d S sc st sj
    obtain_dep ⟨ν,νκ,v,hv⟩ := (sat t).mp (ih t tj) (reg.isCardinal.1.transitive j jκ t tj) d' A S' st.2.2.1 st.2.2.2
    obtain_dep ⟨f,hf⟩ := next.size_le_l Z
    exact ⟨ν,νκ,ZF.exists_compositionInjection z I hf hv⟩
  · exact h.limit_small_l Z hw wκ reg lim jκ sj fun t tj _ A _ d T st =>
      (sat t).mp (ih t tj) (reg.isCardinal.1.transitive j jκ t tj) d A T st.2.2.1 st.2.2.2

/-- 大于原载体基数的任一不可数基数都是临界点函数的固定点。
对每个较早阶段，单独选一个足够大的后继基数来估计该阶段的大小。 -/
theoremₛ Dj_iterable_d.cardinal_fixed_l (Z) {ω κ D X U μ}
    (hw wκ) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (μκ size)
    (it : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U) :
    Dj_index_value_d (ZF.modelsKP (ZFC.models_zf_l Z)) D X U κ κ := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have oκ := card.1
  have lim := ZF.infiniteCardinal_isLimitOrdinal z I hw (ZF.omega_cardinal_l I z hw)
    ⟨card,ZF.exists_inclusionInjection z I (oκ.transitive ω wκ)⟩
  obtain_dep ⟨α,L,Q,G,K,V,s,h⟩ := it.at_l oκ
  obtain_dep ⟨b,B,W,d,S,sκ⟩ := h.at_l s.predecessor_mem
  have st := (h.stages κ b B W d S sκ).1
  have small i (hi : M.mem i κ) a (ia : Rd_entry_d i a K) : M.mem a κ := by
    obtain_dep ⟨Y,N,c,R,si⟩ := h.at_index_l ia
    obtain_dep ⟨v, vk, inf, iv, mv⟩ := ZF.common_cardinal_l I z oκ wκ hi μκ
    obtain_dep ⟨r, next⟩ := ZF.exists_hartogsNumber z I v
    have reg := ZFC.hartogs_regular_l I Z hw inf next
    have wr := (next.2 ω (hw.isOrdinal k)).mpr inf.2
    have ir := (next.2 i (oκ.mem hi)).mpr iv
    have mr := (next.2 μ (oκ.mem μκ)).mpr mv
    obtain_dep ⟨ν, nr, f, hf⟩ := h.small_stage_l Z hw wr reg mr size ir si
    have νκ : M.mem ν κ := by
      rcases KP.ordinal_trichotomy_l k next.1 oκ with eq | lt | gt
      · exact eq ▸ nr
      · exact oκ.transitive r lt ν nr
      · exact (ZF.cardinal_not_le_member_l I z card vk ((next.2 κ oκ).mp gt)).elim
    have ys := (h.stages i a Y N c R si).1
    obtain_dep ⟨_,_,hY⟩ := ys.level
    have trans := ja_value_trans_l (ZF.models_kpi_l z) hY
    have no : ¬ M.MemberSubset κ a := fun hs => by
      obtainₛ g, hg := ⟪κ ↪ Y⟫ using I via (fun x hx => trans a ys.index x (hs x hx))
      balance [ZF.cardinal_not_le_member_l, ZF.exists_compositionInjection, card]
    rcases KP.ordinal_trichotomy_l k ys.ordinal oκ with e | lt | gt
    · subst a
      exact (no fun _ h => h).elim
    · exact lt
    · exact (no (ys.ordinal.transitive κ gt)).elim
  have sub : M.MemberSubset b κ := fun x hx => ((h.index_limit_l z lim sκ.1 x).mp hx).elim
    fun i ⟨a,hi,ia,xa⟩ => oκ.transitive a (small i hi a ia) x xa
  have eq : b = κ := by
    rcases KP.ordinal_trichotomy_l k st.ordinal oκ with e | lt | gt
    · exact e
    · obtain_dep ⟨f,C,cof,_,_,_⟩ := h.critical_sequence_l z lim sκ.1
      exact (ZF.cardinal_not_le_member_l I z card lt ⟨f,cof.isSetInjectionFromTo z I⟩).elim
    · exact (KP.mem_irrefl_d k κ (sub κ gt)).elim
  exact (h.index_value_iff_l z s.predecessor_mem).mpr (eq ▸ sκ.1)

end YesMetaZFC.SetTheory.InnerModel
