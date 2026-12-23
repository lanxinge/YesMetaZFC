import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInputDecoder

/-! # 理论默认参数的单点扩张
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c e g P i x y a b δ n z h q p u w Q T a' b' : M.Domain}

variable (e : Extensional M) in
set_predicate Rp_insert_d / rp_insert_m (P Q δ) in M using e :=
  ⟪δ ∈ P ∧ Q ⊆ P ∧ ∀ z ∈ P, z ∈ Q ∨ Formula.satisfies_extensionalEq_iff_eq(z,δ)⟫

theoremₛ rp_insert_delta_l {n} (P Q δ : Term n) : (rp_insert_m P Q δ).IsDelta0 :=
  .conj (.mem ..) (.conj (.atom ..) (.forallMem _ (.disj (.mem ..) (.atom ..))))

theoremₛ rp_insert_l : Rp_insert_d P Q δ ↔ ∀ z, M.mem z P ↔ M.mem z Q ∨ z = δ := by
  refine ⟨fun h z => ⟨h.2.2 z,?_⟩,fun h =>
    ⟨(h δ).mpr (.inr rfl),fun z hz => (h z).mpr (.inl hz),fun z => (h z).mp⟩⟩
  exact fun g => g.elim (h.2.1 z) (fun e => e.symm ▸ h.1)

variable (e : Extensional M) in
/-- 默认参数为 ⟨本级有限参数,较低级常量包⟩，插入只作用在第一项。 -/
set_predicate Rp_add_d / rp_add_m (x y δ) in M using e :=
  ⟪∃ a ∈ x, ∃ P ∈ a, ∃ b ∈ x, ∃ h ∈ b, kpair0_sat_l(x,P,h) ∧
    ∃ c ∈ y, ∃ Q ∈ c, kpair0_sat_l(y,Q,h) ∧ Rp_insert_d(P,Q,δ)⟫

theoremₛ rp_add_delta_l {n} (x y δ : Term n) : (rp_add_m x y δ).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rp_insert_delta_l ..))))

theoremₛ rp_add_l : Rp_add_d x y δ ↔
    ∃ P Q h, KPair_d M x P h ∧ KPair_d M y Q h ∧ Rp_insert_d P Q δ := by
  constructor
  · rintro ⟨_,_,P,_,_,_,h,_,ph,_,_,Q,_,qh,ins⟩
    exact ⟨P,Q,h,ph,qh,ins⟩
  rintro ⟨P,Q,h,ph,qh,ins⟩
  haveₛ⟨a,ax,pa⟩ := (kpair_union_l M ph _).mpr (.inl rfl)
  haveₛ⟨b,bx,hb⟩ := (kpair_union_l M ph _).mpr (.inr rfl)
  haveₛ⟨c,cy,qc⟩ := (kpair_union_l M qh _).mpr (.inl rfl)
  exact ⟨a,ax,P,pa,b,bx,h,hb,ph,c,cy,Q,qc,qh,ins⟩

theoremₛ Rp_add_d.unique_l (e : Extensional M) (h : Rp_add_d x y δ) (g : Rp_add_d z y δ) :
    x = z := by
  haveₛ⟨P,Q,u,px,qy,ins⟩ := rp_add_l.mp h
  haveₛ⟨T,_,_,tz,qy',ins'⟩ := rp_add_l.mp g
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qy qy'
  have eq := e.eq_of_same_members P T fun i => (rp_insert_l.mp ins i).trans (rp_insert_l.mp ins' i).symm
  exact kpair_unique_l M e px (eq.symm ▸ tz)

variable (e : Extensional M) (o : Bool) in
/-- 后继行的默认值还保存一次低表输入，插入时该部分保持不动。 -/
set_predicate Rp_lift_d / rp_lift_m (x y δ) in M using e,o :=
  ⟪if o then ∃ a ∈ x, ∃ p ∈ a, ∃ b ∈ x, ∃ w ∈ b, kpair0_sat_l(x,p,w) ∧
    ∃ c ∈ y, ∃ q ∈ c, kpair0_sat_l(y,q,w) ∧ Rp_add_d(p,q,δ)
    else Rp_add_d(x,y,δ)⟫

theoremₛ rp_lift_delta_l {n} (o : Bool) (x y δ : Term n) : (rp_lift_m o x y δ).IsDelta0 := by
  cases o
  · exact rp_add_delta_l ..
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rp_add_delta_l ..))))

theoremₛ rp_lift_l : Rp_lift_d true x y δ ↔
    ∃ p q w, KPair_d M x p w ∧ KPair_d M y q w ∧ Rp_add_d p q δ := by
  constructor
  · rintro ⟨_,_,p,_,_,_,w,_,pw,_,_,q,_,qw,ins⟩
    exact ⟨p,q,w,pw,qw,ins⟩
  rintro ⟨p,q,w,pw,qw,ins⟩
  haveₛ⟨a,ax,pa⟩ := (kpair_union_l M pw _).mpr (.inl rfl)
  haveₛ⟨b,bx,wb⟩ := (kpair_union_l M pw _).mpr (.inr rfl)
  haveₛ⟨c,cy,qc⟩ := (kpair_union_l M qw _).mpr (.inl rfl)
  exact ⟨a,ax,p,pa,b,bx,w,wb,pw,c,cy,q,qc,qw,ins⟩

variable {o : Bool}

theoremₛ Rp_lift_d.unique_l (e : Extensional M) (h : Rp_lift_d o x y δ) (g : Rp_lift_d o z y δ) : x = z := by
  cases o
  · exact Rp_add_d.unique_l e h g
  haveₛ⟨p,_,_,a,b,ins⟩ := rp_lift_l.mp h
  haveₛ⟨q,_,_,a',b',ins'⟩ := rp_lift_l.mp g
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M b b'
  exact kpair_unique_l M e a ((ins.unique_l e ins').symm ▸ a')

theoremₛ Rp_lift_d.nonordinal_l (k : M.Models KP) (h : Rp_lift_d o x y δ) : ¬ M.IsOrdinal y := by
  intro oy
  cases o
  · haveₛ⟨_,_,_,_,pair,_⟩ := rp_add_l.mp h
    exact pair.not_transitive_l M (KP.mem_irrefl_d k) oy.transitive
  haveₛ⟨_,_,_,_,pair,_⟩ := rp_lift_l.mp h
  exact pair.not_transitive_l M (KP.mem_irrefl_d k) oy.transitive

end YesMetaZFC.SetTheory.InnerModel
