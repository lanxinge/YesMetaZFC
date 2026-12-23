import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.Model.SetTheory.Source.PresentationIndex
open scoped YesMetaZFC.Tactic.Slim

/-! # 只用低支撑和低函数在另一模型中呈示临界点像

在给定传递集内取名字和比较表。允许重复代表，先收回整个求值图，
再用原有编号对像的任一集合子域编号。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' f g x y a b r A V n z h D : M.Domain}
variable {F q p u β χ μ L Q T U N ρ : M.Domain}

section
set_predicate Eg_probe_d / eg_probe_m (ω V d χ T R p q) in M using (Extensional M) :=
  ⟪∃ m ∈ ω, ∃ a ∈ T, ∃ f ∈ V, rd_triple0_sat_l(p,m,a,f) ∧
    ∃ n ∈ ω, ∃ b ∈ T, ∃ g ∈ V, rd_triple0_sat_l(q,n,b,g) ∧
    ∃ c ∈ T, ∃ U ∈ V, eg_check_sat_l[false] (ω,V,d,χ,d,m,a,f,n,b,g,c,U) ∧ rd_entry0_sat_l(c,U,R)⟫

theoremₛ eg_probe_delta_l {l} (ω V d χ T R p q : Term l) :
    (eg_probe_m ω V d χ T R p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (eg_check_delta_l ..) (rd_entry0_delta_l ..)))))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (dv : M.mem d V) (tt : M.TransitiveSet T) (cl : Rd_closed_d T) (ct : M.mem χ T)
include Z hw ob lv dv tt cl ct

omit ob lv dv in
theoremₛ eg_coord_mem_l (nw : M.mem n ω) (inj : Co_inj0_d n χ a) : M.mem a T :=
  rd_finite_seq_mem_l Z hw cl ct nw (fn0_function_l k (inj.1.mono_target_l (tt _ ct)))

variable (edge : Eg_edge_d k ω X Y j d L F)
    (crit : Wd_crit_d I X j d d') (vx : M.MemberSubset V X)
    (sub : M.MemberSubset χ L) (cd : M.MemberSubset χ d')
    (piece : Eg_piece_d ω χ F V R)
include edge crit vx sub cd piece

/-- 决定两个序数名字的先后只查 χ 以下的测度表，合并后的支撑也在 T 中。 -/
theoremₛ Eg_denote_d.probe_l (left : Eg_denote_d ω V j d χ d p x)
    (right : Eg_denote_d ω V j d χ d q y) :
    Eg_probe_d ω V d χ T R p q ↔ M.mem x y := by
  haveₛ⟨m,a,f,tag,fst,ax⟩ := left
  haveₛ⟨n,b,g,key,snd,by'⟩ := right
  have read := fst.compare_l Z hw ob lv dv dv snd edge.src edge.map crit.image vx cd
    edge.trace sub ax by' false piece
  refine Iff.trans ?_ read.symm
  constructor
  · rintro ⟨_,_,_,_,_,_,tag',_,_,_,_,_,_,key',u,_,r,rv,check,hit⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    obtain ⟨rfl,rfl,rfl⟩ := key.unique_l key'
    exact ⟨u,r,rv,check,hit⟩
  · rintro ⟨u,r,rv,check,hit⟩
    have test := check
    haveₛ⟨_,lw,inj,_⟩ := test
    exact ⟨m,fst.1,a,eg_coord_mem_l Z hw tt cl ct fst.1 fst.2.1,f,fst.2.2.1,tag,
      n,snd.1,b,eg_coord_mem_l Z hw tt cl ct snd.1 snd.2.1,g,snd.2.2.1,key,
      u,eg_coord_mem_l Z hw tt cl ct lw inj,r,rv,check,hit⟩

variable (tn : M.TransitiveSet N) (code : Smem_d I c N S) (th : Sc_theory_d I ω N S)
    (tn' : M.mem T N) (wt : M.mem ω T) (vt : M.mem V T)
include tn code th tn' wt vt

omit edge crit vx sub cd piece in
theoremₛ eg_word_pool_l (oc : M.IsOrdinal χ) :
    ∃ D, M.mem D N ∧ M.MemberSubset D T ∧ ∀ p, M.mem p D ↔ Eg_word_d ω V d χ d p := by
  let φ : UnarySchema 5 := {
    code := closedₛ set! (p ω V d χ T) ⟪∃ q ∈ T, ⌜eg_word_at_m⌝ₚ(ω,V,d,d,p,χ,q)⟫ }
  let ρ := envₛ[ω,V,d,χ,T]
  have sat p : φ.denote ρ p ↔ ∃ q, M.mem q T ∧ Eg_word_at_d ω V d d p χ q := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,eg_word_at_sat_l k]
    rfl
  have vn := tn _ tn' _ vt
  haveₛ⟨D,dn,read⟩ := sc_separate_source_l I Z hw tn code th φ (by
    simp only [schema_read,φ]
    exact .existsMem _ (eg_word_at_delta_l ..)) ρ
    (by rowₛ [tn _ tn' _ wt,tn _ tn' _ ct,tn _ vn _ dv]) tn'
  refine ⟨D,dn,fun _ h => ((read _).mp h).1,fun p => (read p).trans ?_⟩
  constructor
  · intro h
    haveₛ⟨q,_,_,n,_,f,_,tag,ok⟩ := (sat p).mp h.2
    exact ⟨n,q,f,tag,(eg_code_iff_l Z hw ob lv dv).mp ok⟩
  · rintro ⟨n,q,f,tag,name⟩
    have qt := eg_coord_mem_l Z hw tt cl ct name.1 name.2.1
    exact ⟨cl .triple n q f (tt _ wt _ name.1) qt (tt _ vt _ name.2.2.1) p
      (rd_triple_value_l Z.1 tag),(sat p).mpr
      ⟨q,qt,oc,n,name.1,f,name.2.2.1,tag,(eg_code_iff_l Z hw ob lv dv).mpr name⟩⟩

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)
    (agree : Ra_agree_d d V X) (edge : Eg_edge_d k ω X Y j d L F)
    (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d')
    (bound : Eg_bound_d ω X j d L χ)
include hw ob lv agree edge crit cd bound

/-- 允许不同名字给出相同序数。整个值域恰为临界点像。 -/
theoremₛ Eg_edge_d.ordinal_values_l (pool : ∀ p, M.mem p D ↔ Eg_word_d ω V d χ d p) :
    ∃ e, Fn0_d D d' e ∧ (∀ y, M.mem y d' → ∃ p, M.mem p D ∧ Rd_entry_d p y e) ∧
      ∀ p y, Rd_entry_d p y e ↔ Eg_denote_d ω V j d χ d p y := by
  obtainₛ (point) e,fn,read := ⟪p ∈ D ↦ y ∈ d' | Eg_denote_d(ω,V,j,d,χ,d,p,y)⟫ using I
  case value =>
    intro p pd
    haveₛ⟨n,a,f,tag,name⟩ := (pool p).mp pd
    haveₛ⟨y,yd,val,unique⟩ := name.value_l Z hw edge.src edge.map crit.image agree.sub cd crit.image
    refine ⟨y,yd,⟨n,a,f,tag,name,val⟩,?_⟩
    rintro z ⟨_,_,_,key,_,az⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l key
    exact unique _ az
  have test p y : Rd_entry_d p y e ↔ Eg_denote_d ω V j d χ d p y := by
    refine (read p y).trans ⟨And.right,?_⟩
    rintro ⟨n,a,f,key,name,ay⟩
    exact ⟨(pool _).mpr ⟨n,a,f,key,name⟩,n,a,f,key,name,ay⟩
  refine ⟨e,fn0_of_function_l k fn,?_,test⟩
  intro y yd
  haveₛ⟨n,a,f,name,ay⟩ := (edge.hull.names_iff_l Z hw edge.src edge.map crit edge.target
    cd edge.length bound ob lv agree agree.index crit.image y).mp yd
  haveₛ⟨u,key⟩ := I.total a f
  haveₛ⟨p,tag⟩ := I.total n u
  exact ⟨p,(pool p).mpr ⟨n,a,f,⟨u,key,tag⟩,name⟩,(test _ _).mpr ⟨n,a,f,⟨u,key,tag⟩,name,ay⟩⟩

variable (tn : M.TransitiveSet N) (code : Smem_d I c N S) (th : Sc_theory_d I ω N S)
    (tn' : M.mem T N) (wt : M.mem ω T) (vt : M.mem V T)
include tn code th tn' wt vt
variable (tt : M.TransitiveSet T) (cl : Rd_closed_d T) (ct : M.mem χ T)
    (oc : M.IsOrdinal χ) (sub : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
    (rn : M.mem R N) (collapse : Sc_collapse_d I N S)
    (mn : M.mem μ N) (pn : M.mem p N) (num : Sc_index_d μ T p)
include tt cl ct oc sub piece rn collapse mn pn num

/-- 目标模型中无需有嵌入、全长测度或原超幂。只要低表在其中，
就能从名字的隶属序收回临界点像，并将像内的任意给定集合单射到 μ。 -/
theoremₛ Eg_edge_d.ordinal_image_l :
    M.mem d' N ∧ ∀ r, M.mem r N → M.MemberSubset r d' → ∃ g, M.mem g N ∧
      M.IsSetInjectionFromTo I g r μ := by
  haveₛ⟨D,dn,small,pool⟩ := eg_word_pool_l Z hw ob lv agree.index tt cl ct tn code th tn' wt vt oc
  haveₛ⟨e,fn,onto,read⟩ := edge.ordinal_values_l Z hw ob lv agree crit cd bound pool
  let φ : BinarySchema 6 := {
    code := closedₛ set! (q p ω V d χ T R) ⟪⌜eg_probe_m⌝ₚ(ω,V,d,χ,T,R,p,q)⟫ }
  let ρ := envₛ[ω,V,d,χ,T,R]
  have sat a b : φ.denote ρ a b ↔ Eg_probe_d ω V d χ T R a b := readₛ eg_probe_sat_l Z.1 ..
  have vn := tn _ tn' _ vt
  haveₛ⟨Q,qn,shape,test⟩ := sc_relation_source_l Z hw tn code th φ
    (by simp only [schema_read,φ]; exact eg_probe_delta_l ..) ρ
    (by rowₛ [tn _ tn' _ wt,tn _ tn' _ ct,tn _ vn _ agree.index]) dn dn
  have rel : M.IsSetRelationOn I Q D := ⟨shape,fun a b h => ⟨((test _ _).mp h).1,((test _ _).mp h).2.1⟩⟩
  have cmp a b x y (ax : Rd_entry_d a x e) (by' : Rd_entry_d b y e) :
      Rd_entry_d a b Q ↔ M.mem x y := by
    rw [test,and_iff_right (fn.bound_l ax).1,and_iff_right (fn.bound_l by').1,sat]
    exact Eg_denote_d.probe_l Z hw ob lv agree.index tt cl ct edge crit agree.sub sub cd piece
      ((read _ _).mp ax) ((read _ _).mp by')
  have idx := num.mono_l small
  obtain ⟨inside,en⟩ := sc_presentation_l Z hw tn code th collapse dn qn ⟨μ,p,mn,pn,idx⟩
    rel crit.ordinal_image.transitive fn onto cmp
  exact ⟨inside,fun r rn low => idx.quotient_l Z hw tn code th dn mn pn en fn rn
    fun x xr => (onto x (low x xr)).imp fun _ h => h.2⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
