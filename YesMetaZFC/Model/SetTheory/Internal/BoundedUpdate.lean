import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 无需指定值域的赋值更新

直接检查新行、其余各行的保留以及没有额外行。每次只量化图中的记录及其坐标，
所以同一有界式可在有限赋值和任意集合关系上使用。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {p f g i j x y z w : M.Domain}

set_predicate Se_key_d / se_key_m (p i) in M :=
  ⟪∃ v ∈ p, ∃ x ∈ v, kpair0_sat_l(p,i,x)⟫

theoremₛ se_key_delta_l {n} (p i : Term n) : (se_key_m p i).IsDelta0 :=
  .existsMem _ (.existsMem _ (kpair0_delta_l ..))

theoremₛ se_key_l (tag : KPair_d M p j y) : Se_key_d p i ↔ j = i := by
  constructor
  · rintro ⟨_,_,_,_,pair⟩
    exact (kpair_injective_l M tag pair).1
  · rintro rfl
    balance via [(kpair_union_l M tag y).mpr (.inr rfl)]

variable (e : Extensional M) in
set_predicate Se_write_d / se_write_m (f i x g) in M using e :=
  ⟪rd_entry0_sat_l(i,x,g) ∧
    (∀ p ∈ g, kpair0_sat_l(p,i,x) ∨ (p ∈ f ∧ ¬ Se_key_d(p,i))) ∧
    ∀ p ∈ f, p ∈ g ∨ Se_key_d(p,i)⟫

theoremₛ se_write_delta_l {n} (f i x g : Term n) : (se_write_m f i x g).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj
    (.forallMem _ (.disj (kpair0_delta_l ..) (.conj (.mem ..) (.neg (se_key_delta_l ..)))))
    (.forallMem _ (.disj (.mem ..) (se_key_delta_l ..))))

theoremₛ se_write_l (k : M.Models KP) (rel : M.IsSetRelation (kp_pair_l k) f) :
    Se_write_d f i x g ↔ Senv_update_d (kp_pair_l k) f i x g := by
  let I := kp_pair_l k
  constructor
  · rintro ⟨ix,back,keep⟩
    refine ⟨fun p pg => (back p pg).elim (fun tag => ⟨i,x,tag⟩) (fun h => rel p h.1),?_⟩
    intro j y
    constructor
    · rintro ⟨p,tag,pg⟩
      rcases back p pg with code | ⟨pf,ne⟩
      · exact .inl (kpair_injective_l M tag code)
      · exact .inr ⟨fun eq => ne ((se_key_l tag).mpr eq),p,tag,pf⟩
    · rintro (⟨rfl,rfl⟩ | ⟨ne,p,tag,pf⟩)
      · exact ix
      · exact ⟨p,tag,(keep p pf).resolve_right (fun h => ne ((se_key_l tag).mp h))⟩
  · intro h
    refine ⟨(h.2 i x).mpr (.inl ⟨rfl,rfl⟩),?_,?_⟩
    · intro p pg
      obtain_dep ⟨j,y,tag⟩ := h.1 p pg
      rcases (h.2 j y).mp ⟨p,tag,pg⟩ with ⟨rfl,rfl⟩ | ⟨ne,q,code,qf⟩
      · exact .inl tag
      · exact .inr ⟨I.unique code tag ▸ qf,fun k => ne ((se_key_l tag).mp k)⟩
    · intro p pf
      obtain_dep ⟨j,y,tag⟩ := rel p pf
      by_cases eq : j = i
      · exact .inr ((se_key_l tag).mpr eq)
      obtain_dep ⟨q,code,qg⟩ := (h.2 j y).mpr (.inr ⟨eq,p,tag,pf⟩)
      exact .inl (I.unique code tag ▸ qg)

variable (e : Extensional M) in
set_predicate Se_quad_d / se_quad_m (p x y z w) in M using e :=
  ⟪∃ u ∈ p, ∃ v ∈ u, kpair0_sat_l(p,x,v) ∧ rd_triple0_sat_l(v,y,z,w)⟫

theoremₛ se_quad_delta_l {n} (p x y z w : Term n) : (se_quad_m p x y z w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)))

theoremₛ se_quad_l : Se_quad_d p x y z w ↔ Rd_quad_d p x y z w := by
  constructor
  · balance via []
  · rintro ⟨t,zw,v,yt,xv⟩
    balance via [(kpair_union_l M xv v).mpr (.inr rfl)]

end YesMetaZFC.SetTheory.Internal
