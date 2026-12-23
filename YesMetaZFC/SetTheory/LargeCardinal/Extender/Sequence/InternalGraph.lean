import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.BoundedQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.InitialSegment

/-! # 在较高的被动层内还原整张扩张子图
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S d γ P x a t F p w B L Q T U G ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 先在 X × S 上分离出全部命中对，再将每个支撑的纤维收为一张函数图。 -/
private theoremₛ eg_graph_l (og : M.IsOrdinal γ) (ly : InnerModel.Ja_value_d P γ Y)
    (wy : M.mem ω Y) (qy : M.mem Q Y) (ll : M.mem L Y) (xy : M.mem X Y)
    (dy : M.mem d Y) (sy : M.mem S Y) :
    ∃ G, M.mem G Y ∧ Fn0_d S Y G ∧ ∀ a U, Rd_entry_d a U G ↔
      M.mem a S ∧ ∀ x, M.mem x U ↔ Eg_bounded_d ω Q L X d S a x := by
  have cl := (ja_value_closed_l K og ly).1
  haveₛ⟨B,by',prod⟩ := cl.exists_l k .prod xy sy xy
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (p w Q L X d S) ⟪∃ x ∈ X, ∃ a ∈ S, ⌜kpair0_m⌝ₚ(p,x,a) ∧
      ⌜eg_bounded_m⌝ₚ(w,Q,L,X,d,S,a,x)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (eg_bounded_delta_l ..))) }
  let ρ := envₛ[ω,Q,L,X,d,S]
  have sat p : φ.toUnarySchema.denote ρ p ↔
      ∃ x, M.mem x X ∧ ∃ a, M.mem a S ∧ KPair_d M p x a ∧ Eg_bounded_d ω Q L X d S a x := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,eg_bounded_sat_l Z.1]
    rfl
  haveₛ⟨R,ry,cut⟩ := ja_separation_l Z og ly by' φ ρ (by rowₛ)
  have hit {a} (hs : M.mem a S) x : Rd_entry_d x a R ↔ Eg_bounded_d ω Q L X d S a x := by
    constructor
    · rintro ⟨p,tag,pr⟩
      haveₛ⟨_,_,_,_,code,yes⟩ := (sat _).mp ((cut p).mp pr).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag code
      exact yes
    intro yes
    haveₛ⟨p,tag⟩ := I.total x a
    exact ⟨p,tag,(cut _).mpr ⟨(prod _).mpr ⟨x,a,yes.1,hs,tag⟩,
      (sat _).mpr ⟨x,yes.1,a,hs,tag,yes⟩⟩⟩
  haveₛ⟨G,gy,fn,read⟩ := ja_fiber_graph_l Z og ly sy ry
  exact ⟨G,gy,fn,fun a U => (read a U).trans (and_congr_right fun hs =>
    forall_congr' fun x => iff_congr Iff.rfl (hit hs x))⟩

/-- 只要较高的被动层已经含有行号，整张扩张子图就在该层内。
无需假定其有幂集或收集公理，也无需把整条谓词作为集合放进去。 -/
theoremₛ Eg_record_d.internal_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (row : Eg_record_d k ω P L d F X) (og : M.IsOrdinal γ)
    (ly : InnerModel.Ja_value_d P γ Y) (ll : M.mem L Y) : M.mem F Y := by
  haveₛ⟨ol,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨_,xy⟩ := ht.inside_l Z ol lx ol og ly ll
  haveₛ⟨_,_,_,_,⟨_,_,_,_,_,idx,_,_,_,fam⟩,_⟩ := id row
  haveₛ⟨map,_⟩ := idx.recover_l Z hw
  haveₛ⟨_,_,_,_,crit,dc,cl,_⟩ := idx
  have dl := ol.transitive _ cl _ dc
  have wl := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z map)) ol.transitive dl
  have ty := ja_value_trans_l K ly
  have wy := ty _ ll _ wl
  haveₛ⟨S,sy,seq⟩ := ja_fseq_bound_l Z hw og ly wy ll xy (ja_value_closed_l K ol lx).1
    crit.source (ja_value_ordinals_l K ol lx)
  have closed := ja_value_closed_l K og ly
  haveₛ⟨B,by',one⟩ := closed.1.exists_l k .pair ll ll ll
  haveₛ⟨T,tu,prod⟩ := closed.1.exists_l k .prod by' xy by'
  haveₛ⟨Q,cut⟩ := ra_cut_exists_l k P T
  have same t (tx : M.mem t X) : Rd_entry_d L t P ↔ Rd_entry_d L t Q :=
    exists_congr fun p => and_congr_right fun tag =>
      ⟨cut.2 p ((prod _).mpr ⟨L,t,(one _).mpr (.inl rfl),tx,tag⟩),fun pq => (cut.1 _ pq).2⟩
  haveₛ⟨G,gy,fn,read⟩ := eg_graph_l Z og ly wy (closed.2 _ tu _ cut) ll xy (ty _ ll _ dl) sy
  have eq : G = F := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (fn0_function_l k fn).1.1 fam.1.1
    intro a U
    refine (read _ _).trans (Iff.trans ?_ (row.column_l Z hw acc a U).symm)
    apply and_congr
    · exact (seq a).trans (exists_congr fun _ => and_congr Iff.rfl
        ⟨fn0_of_function_l k,fn0_function_l k⟩)
    exact forall_congr' fun x => iff_congr Iff.rfl
      (eg_bounded_iff_l k hw (ol.transitive _ wl) (ol.transitive _ dl) (ja_value_trans_l K lx) seq same)
  exact eq ▸ gy

end YesMetaZFC.SetTheory.LargeCardinal
