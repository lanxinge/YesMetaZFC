import YesMetaZFC.Model.SetTheory.EM.InternalParameters
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.Collapse.RelationExistence
import YesMetaZFC.SetTheory.RankImage
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 任意序数长度的带标记项与实际下降秩 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 只替换序数标签的范围，仍使用同一实常元标签与弱 Skolem 字母。 -/
theoremₛ bl_alphabet_l (z : M.Models ZF) (α B o p : M.Domain) (ne : o ≠ p) :
    ∃ A, Ep_alphabet_d α B A o p := by
  let J := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨C,hC⟩ := ZF.exists_cartesianRow z J o B
  obtain_dep ⟨D,hD⟩ := ZF.exists_cartesianRow z J p α
  obtainₛ A, hA := ⟪C ∪ D⟫
  exact ⟨A,ne,fun x => (hA x).trans (or_congr (hC x) (hD x))⟩

set_predicate Bl_uses_d / bl_uses_m (p w a) in M :=
  ⟪∃ i t, rd_entry0_sat_l(i, t, w) ∧ kpair0_sat_l(t, p, a)⟫


private set_predicate Bl_seen_d / bl_seen_m (s p i a) in M :=
  ⟪∃ t l w, rd_entry0_sat_l(i, t, s) ∧ kpair0_sat_l(t, l, w) ∧ bl_uses_sat_l(p, w, a)⟫


variable (z : M.Models ZF) in
set_predicate Bl_place_d / bl_place_m (H f) in M using (kp_pair_l (ZF.modelsKP z)), z.1 :=
  ⟪(∃ D, Formula.satisfies_isFunctionFromTo_iff(f, D, H)) ∧ (∀ a b x y, a ∈ b → rd_entry0_sat_l(a, x, f) →
    rd_entry0_sat_l(b, y, f) → x ∈ y)⟫


set_predicate Bl_covers_d / bl_covers_m (p w f) in M :=
  ⟪∀ a, bl_uses_sat_l(p, w, a) → ∃ x, rd_entry0_sat_l(a, x, f)⟫


variable (z : M.Models ZF) in
/-- 关系只在覆盖两个项支撑的递增赋值上读取；同一赋值可用于整个假设的下降链。 -/
set_predicate Bl_edge_d / bl_edge_m (ω c X B o p H a b) in M using z.1, z, (kp_pair_l (ZF.modelsKP z)) :=
  ⟪∃ l w k v, kpair0_sat_l(a, l, w) ∧ kpair0_sat_l(b, k, v) ∧ (∀ f, bl_place_sat_l(H, f) →
    bl_covers_sat_l(p, w, f) → bl_covers_sat_l(p, v, f) →
    (∀ x y, ep_eval_sat_l(ω, c, X, B, o, p, l, w, f, x) → ep_eval_sat_l(ω, c, X, B, o, p, k, v, f, y) →
    x ∈ y))⟫


/-- 从同一测度大集的原递增枚举取一个实际序型副本，无须截断待实现的 α。 -/
theoremₛ bl_place_exists_l {ω κ α H e S}
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (card : M.IsCardinal I κ)
    (oa : M.IsOrdinal α) (sub : M.MemberSubset S α) (cnt : M.CardinalLessOrEqual I S ω)
    (eH : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ) :
    ∃ f, M.IsSetFunctionFromTo I f S H ∧ Bl_place_d Z H f := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨R,β,read,order,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I oa sub
  have ob := type.isOrdinal Z I order
  obtain_dep ⟨g,cl,onto⟩ := type
  have gf : M.IsSetFunctionFromTo I g S β :=
    ⟨cl.1,cl.2.1,fun x hx => ((cl.2.1 x).mp hx).imp fun y h => ⟨(onto y).mpr ⟨x,h⟩,h⟩⟩
  have gj : M.IsSetBijectionFromTo I g S β :=
    ⟨⟨gf,cl.isSetInjective Z I order⟩,fun y hy => ((onto y).mp hy).imp fun x hx =>
      ⟨gf.input_mem_of_pairMember hx,hx⟩⟩
  obtainₛ j, bj := ⟪invₛ(g)⟫ via gj
  obtain_dep ⟨i,ii⟩ := cnt
  have small : M.CardinalLessOrEqual I β ω := ZF.exists_compositionInjection Z I bj.1 ii
  have βκ : M.mem β κ := by
    rcases Structure.IsOrdinal.trichotomy Z.1 ob oκ (KP.difference_exists_d k)
      (KP.intersection_exists_d k β κ) with eq | lt | gt
    · have h : M.CardinalLessOrEqual I κ ω := Z.1.eq_of_same_members β κ eq ▸ small
      exact (card.2 ω wκ (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (oκ.transitive ω wκ)) h)).elim
    · exact lt
    · obtainₛ l, hl := ⟪κ ↪ β⟫ using I via (ob.transitive κ gt)
      obtain_dep ⟨q,hq⟩ := small
      exact (card.2 ω wκ (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_inclusionInjection Z I (oκ.transitive ω wκ)) (ZF.exists_compositionInjection Z I hl hq))).elim
  obtainₛ f, ff, comp := ⟪e ∘ g⟫ via (gf.mono_target_l I (oκ.transitive β βκ)), eH
  refine ⟨f,ff,⟨S,ff⟩,fun a b x y ab ax by' => ?_⟩
  obtain_dep ⟨_,i,ai,ix⟩ := (comp a x).mp ax
  obtain_dep ⟨_,j,bj,jy⟩ := (comp b y).mp by'
  have ij := (cl.relation_iff_mem Z I order ai bj).mp
    ((read a b).mpr ⟨gf.input_mem_of_pairMember ai,gf.input_mem_of_pairMember bj,ab⟩)
  balance [inc.2, eH.input_mem_of_pairMember]

/-- 每个实际有限词的序数支撑都是可数的，允许实常元和重复的序数槽。 -/
private theoremₛ bl_uses_countable_l {ω A p w n S} (hw : M.IsOmega ω)
    (word : M.IsSetFunctionFromTo I w n A) (hn : M.mem n ω)
    (support : ∀ a, M.mem a S ↔ Bl_uses_d p w a) :
    M.CardinalLessOrEqual I S ω := by
  obtainₛ D, atD := ⟪i ∈ n | ∃ x, ∃ a, Rd_entry_d(i, a, w) ∧ KPair_d(a, p, x)⟫
  obtainₛ f, ff, read := ⟪i ∈ D ↦ x ∈ S | ∃ a, Rd_entry_d(i, a, w) ∧ KPair_d(a, p, x)⟫ using I
  case unique =>
    intro i _ x y hx hy
    obtain_dep ⟨a,ia,ap⟩ := hx
    obtain_dep ⟨b,ib,bp⟩ := hy
    obtain rfl := word.1.2 i a b ia ib
    exact (kpair_injective_l M ap bp).2
  case bound =>
    intro i x _ ix
    obtain_dep ⟨a,ia,ax⟩ := ix
    exact (support x).mpr ⟨i,a,ia,ax⟩
  have onto x (hx : M.mem x S) : ∃ i, M.mem i D ∧ Rd_entry_d i x f := by
    obtain_dep ⟨i,a,ia,ap⟩ := (support x).mp hx
    have s : ∃ a, Rd_entry_d i a w ∧ KPair_d M a p x := ⟨a,ia,ap⟩
    have iD := (atD i).mpr ⟨word.input_mem_of_pairMember ia,x,s⟩
    exact ⟨i,iD,(read i x).mpr ⟨iD,s⟩⟩
  obtain_dep ⟨g,gg⟩ := ZFC.surjection_bound_l I zC ff onto
  obtainₛ q, qq := ⟪D ↪ ω⟫ using I via (fun i hi =>
    hw.transitive (ZF.modelsKP Z) n hn i ((atD i).mp hi).1)
  balance [ZF.exists_compositionInjection Z]

omit zC in
theoremₛ bl_eval_exists_l (z) {ω α B A o p c X u C S T D K H f Q l w n}
    (abc : Ep_alphabet_d α B A o p) (subB : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C S T D K) (lT : M.mem l T)
    (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) w n A) (hn)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f Q H) (subH : M.MemberSubset H X)
    (cover : Bl_covers_d p w f) :
    ∃ x, M.mem x X ∧ Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w f x := by
  let J := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨s,sf,inst⟩ := Ep_inst_d.exists_l z abc subB word (ff.mono_target_l J subH)
    (fun i a j ia aj => by
      obtain_dep ⟨x,jx⟩ := cover j ⟨i,a,ia,aj⟩
      exact ff.input_mem_of_pairMember jx)
  obtain_dep ⟨a,pair⟩ := J.total l s
  have ha := (weak.domain a).mpr ⟨l,lT,s,(weak.params s).mpr ⟨n,hn,sf⟩,pair⟩
  obtain_dep ⟨x,hx,ax⟩ := weak.graph.2.2 a ha
  obtain_dep ⟨_,q,i,l',s',li,ps,v⟩ := (weak.spec a x).mp ax
  exact_pack ⟨x,hx,s,a,sf.1.1,inst,pair,q,i,l',s',li,ps,v⟩

/-- 在任意实际序数长度上构造项域、成员比较表及其严格下降的实际秩图。 -/
theoremₛ bl_rank_l {ω κ α H e B B₀ c X C S T D K o p}
    (hw card wκ oa eH inc)
    (subB : M.MemberSubset B₀ X) (subH)
    (weak : Wsk_d I ω c X B C S T D K) (ne) :
    ∃ A W F R β k, Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d I ω A W ∧
      M.IsCartesianProduct I F T W ∧
      (∀ a b, Rd_entry_d a b R ↔ M.mem a F ∧ M.mem b F ∧ Bl_edge_d Z ω c X B o p H a b) ∧
      M.IsOrdinal β ∧ Fn0_d F β k ∧
      ∀ a b x y, Rd_entry_d a b R → Rd_entry_d a x k → Rd_entry_d b y k → M.mem x y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨A,abc⟩ := bl_alphabet_l Z α B₀ o p ne
  obtain_dep ⟨W,words⟩ := ZF.fseq_space_exists_l I Z hw A
  obtainₛ F, terms := ⟪T × W⟫ using I
  obtainₛ R, _rel, edge := ⟪a, b ∈ F | Bl_edge_d(ω, c, X, B, o, p, H, a, b)⟫ using I
  have wf : Wf_rel_d F R := by
    apply wf_of_no_desc_l Z (ZFC.dc_l I zC hw)
    intro h hh desc
    let ρ : Env M 2 := ⟨fun i => [h,p].get i,fun _ => p⟩
    let ψ : BinarySchema 2 := {
      code := closedₛ[bl_seen_m_freeClosed _ _ _ _ rfl rfl rfl rfl] bl_seen_m (.bound 2) (.bound 3) (.bound 1) .newest }
    have uses i a : ψ.denote ρ i a ↔ ∃ t l w, Rd_entry_d i t h ∧
        KPair_d M t l w ∧ Bl_uses_d p w a := readₛ bl_seen_sat_l Z.1 ((ρ.push i).push a) ..
    obtainₛ U, hU := ⟪a ∈ α | ∃ i ∈ ω, Bl_seen_d(h, p, i, a)⟫
    have support a : M.mem a U ↔ M.mem a α ∧ ∃ i, M.mem i ω ∧ ψ.denote ρ i a :=
      (hU a).trans (and_congr_right fun _ => exists_congr fun i =>
        and_congr_right fun _ => (uses i a).symm)
    have useα {n w a} (fn : M.IsSetFunctionFromTo I w n A) (ha : Bl_uses_d p w a) : M.mem a α := by
      obtain_dep ⟨i,b,ib,ba⟩ := ha
      rcases (abc.read b).mp (fn.output_mem_of_pairMember ib) with ⟨v,vB,bv⟩ | ⟨v,vα,bv⟩
      · exact (ne (kpair_injective_l M bv ba).1).elim
      · exact (kpair_injective_l M bv ba).2 ▸ vα
    have cnt : M.CardinalLessOrEqual I U ω := by
      apply ZFC.countable_cover_l I zC hw ψ ρ (ZF.exists_inclusionInjection Z I (fun _ h => h))
      · intro i hi L hL
        obtain_dep ⟨t,tF,it⟩ := hh.2.1 i hi
        obtain_dep ⟨l,_,w,hw',tw⟩ := (terms t).mp tF
        obtain_dep ⟨n,hn,fn⟩ := (words w).mp hw'
        refine bl_uses_countable_l zC hw (p := p) fn hn (fun a => (hL a).trans ⟨?_,?_⟩)
        · rintro ⟨_,hai⟩
          obtain_dep ⟨v,k,s,iv,vs,us⟩ := (uses i a).mp hai
          obtain rfl := (fn0_function_l kp hh).1.2 i v t iv it
          obtain_dep ⟨_,eq⟩ := kpair_injective_l M vs tw
          exact eq ▸ us
        · intro ha
          have read := (uses i a).mpr ⟨t,l,w,it,tw,ha⟩
          exact ⟨(support a).mpr ⟨useα fn ha,i,hi,read⟩,read⟩
      · exact fun a ha => ((support a).mp ha).2
    obtain_dep ⟨f,ff,place⟩ := bl_place_exists_l zC card.1 wκ card oa (fun a ha => ((support a).mp ha).1) cnt eH inc
    have cover {i t l w} (it : Rd_entry_d i t h) (tw : KPair_d M t l w) : Bl_covers_d p w f := by
      obtain_dep ⟨l',_,w',hw',tw'⟩ := (terms t).mp (hh.bound_l it).2
      obtain_dep ⟨el,ew⟩ := kpair_injective_l M tw' tw
      subst l' w'
      obtain_dep ⟨_,_,fn⟩ := (words w).mp hw'
      intro a ha
      exact (ff.2.2 a ((support a).mpr ⟨useα fn ha,i,(hh.bound_l it).1,(uses i a).mpr ⟨t,l,w,it,tw,ha⟩⟩)).imp
        fun x hx => hx.2
    obtainₛ F₀, rF₀ := ⟪ranₛ(h)⟫ via fn0_function_l kp hh
    obtainₛ g, gg, rg := ⟪t ∈ F₀ ↦ x ∈ X | ∃ l w, KPair_d(t, l, w) ∧ Ep_eval_d(ω, c, X, B, o, p, l, w, f, x)⟫ using I
    case total =>
      intro t ht
      obtain_dep ⟨i,it⟩ := (rF₀ t).mp ht
      obtain_dep ⟨l,hl,w,hw',tw⟩ := (terms t).mp (hh.bound_l it).2
      obtain_dep ⟨n,hn,fn⟩ := (words w).mp hw'
      obtain_dep ⟨x,_,ev⟩ := bl_eval_exists_l Z abc subB weak hl fn hn ff subH (cover it tw)
      exact ⟨x,⟨l,w,tw,ev⟩⟩
    case unique =>
      intro t _ x y hx hy
      obtain_dep ⟨l,w,tw,hx⟩ := hx
      obtain_dep ⟨l',w',tw',hy⟩ := hy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tw' tw
      exact Ep_eval_d.unique_l Z hx hy
    case bound =>
      intro t _ ht ev
      obtain_dep ⟨i,it⟩ := (rF₀ t).mp ht
      obtain_dep ⟨l,hl,w,hw',tw⟩ := (terms t).mp (hh.bound_l it).2
      obtain_dep ⟨n,hn,fn⟩ := (words w).mp hw'
      obtain_dep ⟨x,hx,vx⟩ := bl_eval_exists_l Z abc subB weak hl fn hn ff subH (cover it tw)
      obtain_dep ⟨l',w',tw',vy⟩ := ev
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tw' tw
      exact Ep_eval_d.unique_l Z vx vy ▸ hx
    have hf₀ : M.IsSetFunctionFromTo I h ω F₀ :=
      ⟨(fn0_function_l kp hh).1,(fn0_function_l kp hh).2.1,fun i hi =>
        (hh.2.1 i hi).imp fun t ht => ⟨(rF₀ t).mpr ⟨i,ht.2⟩,ht.2⟩⟩
    obtainₛ q, qf, qread := ⟪g ∘ h⟫ via hf₀, gg
    obtain_dep ⟨P,wp,readP⟩ := wf_membership_l Z X
    refine_balance [wf_no_desc_l Z, fn0_of_function_l]
    intro i j x y ij ix jy
    obtain_dep ⟨_,a,ia,ax⟩ := (qread i x).mp ix
    obtain_dep ⟨_,b,jb,by'⟩ := (qread j y).mp jy
    obtain_dep ⟨l,w,k,v,bw,av,br⟩ := ((edge b a).mp (desc i j a b ij ia jb)).2.2
    obtain_dep ⟨l',w',bw',hy⟩ := ((rg b y).mp by').2
    obtain_dep ⟨k',v',av',hx⟩ := ((rg a x).mp ax).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bw' bw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M av' av
    exact (readP y x).mpr ⟨qf.output_mem_of_pairMember jy,qf.output_mem_of_pairMember ix,
      br f place (cover jb bw) (cover ia av) y x hy hx⟩
  obtain_dep ⟨Y,k,kf,kr,_,tr⟩ := wc_collapse_l (ZF.modelsKP Z) (ZF.separates_l Z) wf
  obtain_dep ⟨β,v,ob,vf,_,read⟩ := ZF.rk_image_l I Z tr
  obtainₛ g, gf, values := ⟪v ∘ k⟫ via (fn0_function_l kp kf), vf
  refine_pack ⟨A,W,F,R,β,g,abc,words,terms,edge,ob,fn0_of_function_l kp gf,?_⟩
  intro a b x y ab ax by'
  obtain_dep ⟨aF,u,au,ux⟩ := (values a x).mp ax
  obtain_dep ⟨_,v,bv,vy⟩ := (values b y).mp by'
  exact ZF.rk_member_l I Z ((read u x).mp ux).2 ((read v y).mp vy).2
    (((kr.2 b v bv).2.2 u).mpr ⟨a,aF,ab,au⟩)

end YesMetaZFC.SetTheory.Internal
