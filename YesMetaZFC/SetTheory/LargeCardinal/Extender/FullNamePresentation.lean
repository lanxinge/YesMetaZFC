import YesMetaZFC.SetTheory.LargeCardinal.Extender.FullNameRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 较高层内重建行超幂的域和关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ f g P x y a A n t h D F q p m B : M.Domain}
variable {J L T N ξ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (lx : InnerModel.Ja_value_d A L X) (ht : Ra_height_d L X)
    (edge : Eg_edge_d k ω X Y j d L F)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (ll : M.mem L N) (xn : M.mem X N)
include Z hw lx ht edge og ln ll xn

/-- 较高层只要包含行号层，就能从中分离出全部实际的内部函数名字。 -/
theoremₛ Eg_edge_d.word_set_l :
    ∃ D, M.mem D N ∧ M.MemberSubset D X ∧ ∀ p, M.mem p D ↔ Eg_word_d ω X d L X p := by
  haveₛ⟨_,crit,_⟩ := edge.critical
  have lim := ht.nonempty_limit_l Z edge.length lx crit.source
  have sub := ja_value_trans_l K ln _ xn
  have wx := edge.src.transitive _ crit.source _ (crit.above_omega_l Z hw edge.map)
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (p ω X d L) ⟪∃ a ∈ X, ⌜eg_word_at_m⌝ₚ(ω,X,d,X,p,L,a)⟫
    delta0 := deltaₛ .existsMem _ (eg_word_at_delta_l ..) }
  let ξ := envₛ[ω,X,d,L]
  have sat p : φ.toUnarySchema.denote ξ p ↔ ∃ a, M.mem a X ∧ Eg_word_at_d ω X d X p L a := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,eg_word_at_sat_l k]
    rfl
  haveₛ⟨D,dn,read⟩ := ja_separation_l Z og ln xn φ ξ (by rowₛ [sub _ wx,sub _ crit.source])
  refine ⟨D,dn,fun _ h => ((read _).mp h).1,fun p => (read p).trans ⟨?_,fun word => ?_⟩⟩
  · rintro ⟨_,hit⟩
    haveₛ⟨a,_,_,m,_,g,_,tag,code⟩ := (sat p).mp hit
    exact ⟨m,a,g,tag,(eg_code_iff_l Z hw edge.length lx crit.source).mp code⟩
  refine ⟨word.mem_l Z hw ht edge.src.closed lim (fun _ h => h),(sat _).mpr ?_⟩
  haveₛ⟨n,a,f,tag,name⟩ := word
  have ax := eg_support_mem_l Z hw ht edge.src.closed name.1 name.2.1 (hw.subset_limitOrdinal k lim)
  exact ⟨a,ax,edge.length,n,name.1,f,name.2.2.1,tag,
    (eg_code_iff_l Z hw edge.length lx crit.source).mpr name⟩

/-- 用整张低表在 N 内重建名字域和名字间的隶属关系。
坍塌到给定目标的图先在背景中取，允许重名。 -/
theoremₛ Eg_edge_d.presentation_l (pn : M.mem P N) (piece : Eg_piece_d ω L F X P) :
    ∃ D R J, M.mem D N ∧ M.MemberSubset D X ∧ M.mem R N ∧ M.IsSetRelationOn I R D ∧
      Wc_map_d D R Y J ∧ ∀ p y, Rd_entry_d p y J ↔ Eg_denote_d ω X j d L X p y := by
  haveₛ⟨D,dn,dx,dom⟩ := edge.word_set_l Z hw lx ht og ln ll xn
  haveₛ⟨_,crit,ld⟩ := edge.critical
  have sub := ja_value_trans_l K ln _ xn
  have wx := edge.src.transitive _ crit.source _ (crit.above_omega_l Z hw edge.map)
  haveₛ⟨T,tn,prod⟩ := ja_prod_l k (ja_value_closed_l K og ln).1 dn dn
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (t D ω X d L P) ⟪∃ p ∈ D, ∃ q ∈ D, ⌜kpair0_m⌝ₚ(t,p,q) ∧
      ⌜eg_link_m⌝ₚ(ω,X,d,L,P,p,q)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (eg_link_delta_l ..))) }
  let ξ := envₛ[D,ω,X,d,L,P]
  have sat t : φ.toUnarySchema.denote ξ t ↔
      ∃ p, M.mem p D ∧ ∃ q, M.mem q D ∧ KPair_d M t p q ∧ Eg_link_d ω X d L P p q := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,eg_link_sat_l Z.1]
    rfl
  haveₛ⟨R,rn,read⟩ := ja_separation_l Z og ln tn φ ξ (by rowₛ [sub _ wx,sub _ crit.source])
  have rel : M.IsSetRelationOn I R D := by
    constructor
    · intro t tr
      haveₛ⟨p,_,q,_,key⟩ := (prod _).mp ((read _).mp tr).1
      exact ⟨p,q,key⟩
    rintro p q ⟨t,key,tr⟩
    haveₛ⟨_,pd,_,qd,tag⟩ := (prod _).mp ((read _).mp tr).1
    obtain ⟨rfl,rfl⟩ := I.injective key tag
    exact ⟨pd,qd⟩
  have pair {p q} (pd : M.mem p D) (qd : M.mem q D) : Rd_entry_d p q R ↔ Eg_link_d ω X d L P p q := by
    constructor
    · rintro ⟨t,key,tr⟩
      haveₛ⟨_,_,_,_,tag,hit⟩ := (sat _).mp ((read _).mp tr).2
      obtain ⟨rfl,rfl⟩ := I.injective key tag
      exact hit
    intro hit
    haveₛ⟨t,key⟩ := I.total p q
    exact ⟨t,key,(read _).mpr ⟨(prod _).mpr ⟨p,pd,q,qd,key⟩,(sat _).mpr ⟨p,pd,q,qd,key,hit⟩⟩⟩
  obtainₛ J,fn,eval := ⟪p ∈ D ↦ y ∈ Y | Eg_denote_d(ω,X,j,d,L,X,p,y)⟫ using I
  case total =>
    intro p pd
    haveₛ⟨y,py,_⟩ := ((dom _).mp pd).denote_l Z hw edge.length lx edge.map crit.image ld
    exact ⟨y,py⟩
  case unique =>
    intro p pd x y px py
    haveₛ⟨_,_,uniq⟩ := ((dom _).mp pd).denote_l Z hw edge.length lx edge.map crit.image ld
    balance [uniq]
  case bound =>
    rintro _ _ _ ⟨n,a,f,_,⟨nw,inj,fx,fm⟩,val⟩
    exact (edge.hull.read _).mpr ⟨n,nw,a,inj,f,fx,fm,val⟩
  have law p y := (eval p y).trans (and_iff_right_of_imp (fun ⟨n,a,f,key,name,_⟩ =>
    (dom _).mpr ⟨n,a,f,key,name⟩))
  have onto (y : M.Domain) (yy : M.mem y Y) : ∃ p, M.mem p D ∧ Rd_entry_d p y J := by
    haveₛ⟨n,nw,a,inj,f,fx,ff,val⟩ := (edge.hull.read _).mp yy
    haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a f
    exact ⟨p,(dom _).mpr ⟨n,a,f,tag,nw,inj,fx,ff⟩,(law _ _).mpr ⟨n,a,f,tag,⟨nw,inj,fx,ff⟩,val⟩⟩
  refine ⟨D,R,J,dn,dx,rn,rel,⟨edge.target,fn0_of_function_l k fn,onto,?_⟩,law⟩
  intro q qd y _ qy x xy
  have cmp {p} (pd : M.mem p D) (px : Rd_entry_d p x J) : Rd_entry_d p q R ↔ M.mem x y :=
    (pair pd qd).trans (((law _ _).mp px).link_l Z hw lx ht edge piece ((law _ _).mp qy))
  constructor
  · intro hit
    haveₛ⟨p,pd,px⟩ := onto _ xy
    exact ⟨p,pd,(cmp pd px).mpr hit,px⟩
  exact fun ⟨_,pd,pq,px⟩ => (cmp pd px).mp pq

end YesMetaZFC.SetTheory.LargeCardinal
