import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGuardBuild

/-! # 序数实参与默认参数的统一译码

用单射 f 同时给整个序数域和域外的一个标记编号，d 为后者的编号。
默认参数在首级是 p，在继承级是 ⟨p,b,q,T⟩。后一种情况只替换第一坐标，
原有的整表见证保留在同一个尾部中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (e : Extensional M) (o : Bool) in
private set_predicate Sbc_addr_d / sbc_addr_m (x y r w) in M using e,o :=
  ⟪∃ a ∈ r, ∃ p ∈ a, ∃ b ∈ r, ∃ z ∈ b, kpair0_sat_l(r,p,z) ∧
    ∃ s ∈ z, ∃ f ∈ s, ∃ t ∈ z, ∃ d ∈ t, kpair0_sat_l(z,f,d) ∧
      ((Formula.satisfies_extensionalEq_iff_eq(y,d) ∧
        (if o then kpair0_sat_l(x,p,w) else Formula.satisfies_extensionalEq_iff_eq(x,p))) ∨
       (¬ Formula.satisfies_extensionalEq_iff_eq(y,d) ∧ rd_entry0_sat_l(x,y,f)))⟫

variable (e : Extensional M) (o : Bool) in
set_predicate Sbc_decode_d / sbc_decode_m (x y u) in M using e,o :=
  ⟪if o then ∃ a ∈ u, ∃ r ∈ a, ∃ b ∈ u, ∃ w ∈ b,
      kpair0_sat_l(u,r,w) ∧ Sbc_addr_d(x,y,r,w)
    else Sbc_addr_d(x,y,u,u)⟫

private theoremₛ sbc_addr_delta_l {n} (o : Bool) (x y r w : Term n) :
    (sbc_addr_m o x y r w).IsDelta0 := by
  apply Formula.IsDelta0.existsMem
  repeat apply Formula.IsDelta0.existsMem
  apply Formula.IsDelta0.conj (kpair0_delta_l ..)
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (kpair0_delta_l ..) (.disj (.conj (.atom ..) ?_) (.conj (.neg (.atom ..)) (rd_entry0_delta_l ..)))
  cases o
  · exact .atom ..
  · exact kpair0_delta_l ..

theoremₛ sbc_decode_delta_l {n} (o : Bool) (x y u : Term n) :
    (sbc_decode_m o x y u).IsDelta0 := by
  cases o
  · exact sbc_addr_delta_l ..
  · exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (sbc_addr_delta_l ..)))))

private theoremₛ sbc_addr_l (o : Bool) (tag : Rd_triple_d r p f d) :
    Sbc_addr_d o x y r w ↔
      ((y = d ∧ (if o then KPair_d M x p w else x = p)) ∨ (y ≠ d ∧ Rd_entry_d x y f)) := by
  obtain ⟨z,fd,pz⟩ := tag
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,code,_,_,_,_,_,_,_,_,pair,h⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair fd
    exact h
  · intro h
    obtain_dep ⟨a,ar,pa⟩ := (kpair_union_l M pz p).mpr (.inl rfl)
    obtain_dep ⟨b,br,zb⟩ := (kpair_union_l M pz z).mpr (.inr rfl)
    obtain_dep ⟨s,sz,fs⟩ := (kpair_union_l M fd f).mpr (.inl rfl)
    obtain_dep ⟨t,tz,dt⟩ := (kpair_union_l M fd d).mpr (.inr rfl)
    exact ⟨a,ar,p,pa,b,br,z,zb,pz,s,sz,f,fs,t,tz,d,dt,fd,h⟩

/-- 两个默认参数具有相同的见证尾部。 -/
def Sbc_param_d (o : Bool) (u v f d : M.Domain) : Prop :=
  ∃ p r, Rd_triple_d r p f d ∧
    (if o then ∃ w, KPair_d M v r w ∧ KPair_d M u p w else v = r ∧ u = p)

theoremₛ Sbc_param_d.read_l (e : Extensional M) {o} (h : Sbc_param_d o u v f d) :
    Sbc_decode_d o x y v ↔ (y = d ∧ x = u) ∨ (y ≠ d ∧ Rd_entry_d x y f) := by
  obtain_dep ⟨p,r,tag,same⟩ := h
  cases o
  · obtain ⟨rfl,rfl⟩ := same
    exact sbc_addr_l false tag
  · obtain_dep ⟨w,rw,pw⟩ := same
    have read := sbc_addr_l (x := x) (y := y) (w := w) true tag
    have eq : KPair_d M x p w ↔ x = u := ⟨fun h => kpair_unique_l M e h pw,fun h => h.symm ▸ pw⟩
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,src,addr⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M src rw
      exact ((read.mp addr).imp_left (And.imp_right eq.mp))
    · intro yes
      obtain_dep ⟨a,av,ra⟩ := (kpair_union_l M rw r).mpr (.inl rfl)
      obtain_dep ⟨b,bv,wb⟩ := (kpair_union_l M rw w).mpr (.inr rfl)
      exact ⟨a,av,r,ra,b,bv,w,wb,rw,read.mpr (yes.imp_left (And.imp_right eq.mpr))⟩

end YesMetaZFC.SetTheory.InnerModel
