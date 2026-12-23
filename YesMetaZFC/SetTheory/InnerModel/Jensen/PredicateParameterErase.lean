import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairOrder

/-! # 只改动参数包的低坐标
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c e R P i x y a b r n t h q p u v w Q W : M.Domain}

variable (e : Extensional M) in
/-- 从 q 的有限序数部分删掉 W，参数包的其余坐标不变。 -/
set_predicate Rp_erase_d / rp_erase_m (q p W) in M using e :=
  ⟪∃ a ∈ q, ∃ Q ∈ a, ∃ b ∈ q, ∃ h ∈ b, kpair0_sat_l(q,Q,h) ∧
    ∃ c ∈ p, ∃ P ∈ c, kpair0_sat_l(p,P,h) ∧ P ⊆ Q ∧ ∀ i ∈ Q, (i ∈ P ↔ i ∉ W)⟫

theoremₛ rp_erase_delta_l {n} (q p W : Term n) :
    (rp_erase_m q p W).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.neg (.mem ..))))))))

theoremₛ rp_erase_l :
    Rp_erase_d q p W ↔ ∃ Q P h, KPair_d M q Q h ∧ KPair_d M p P h ∧ Rmp_high_d W Q P := by
  constructor
  · rintro ⟨_,_,Q,_,_,_,h,_,qh,_,_,P,_,ph,sub,high⟩
    exact ⟨Q,P,h,qh,ph,fun i => ⟨fun ip => ⟨sub _ ip,(high i (sub _ ip)).mp ip⟩,
      fun t => (high i t.1).mpr t.2⟩⟩
  rintro ⟨Q,P,h,qh,ph,high⟩
  haveₛ⟨a,aq,qa⟩ := (kpair_union_l M qh _).mpr (.inl rfl)
  haveₛ⟨b,bq,hb⟩ := (kpair_union_l M qh _).mpr (.inr rfl)
  haveₛ⟨c,cp,pc⟩ := (kpair_union_l M ph _).mpr (.inl rfl)
  exact ⟨a,aq,Q,qa,b,bq,h,hb,qh,c,cp,P,pc,ph,fun _ t => ((high _).mp t).1,
    fun i iq => (high i).trans (and_iff_right iq)⟩

theoremₛ Rp_erase_d.unique_l (e : Extensional M) (a : Rp_erase_d q p W) (b : Rp_erase_d q r W) :
    p = r := by
  haveₛ⟨Q,P,h,qh,ph,high⟩ := rp_erase_l.mp a
  haveₛ⟨_,R,_,tag,rh,cut⟩ := rp_erase_l.mp b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qh tag
  have eq := e.eq_of_same_members P R fun i => (high i).trans (cut i).symm
  exact kpair_unique_l M e ph (eq.symm ▸ rh)

variable (e : Extensional M) (o : Bool) in
/-- 后继行的默认值还保存一次低表输入，删去低位时该部分保持不动。 -/
set_predicate Rp_trim_d / rp_trim_m (x y W) in M using e,o :=
  ⟪if o then ∃ a ∈ x, ∃ p ∈ a, ∃ b ∈ x, ∃ w ∈ b, kpair0_sat_l(x,p,w) ∧
    ∃ c ∈ y, ∃ q ∈ c, kpair0_sat_l(y,q,w) ∧ Rp_erase_d(p,q,W)
    else Rp_erase_d(x,y,W)⟫

theoremₛ rp_trim_delta_l {n} (o : Bool) (x y W : Term n) : (rp_trim_m o x y W).IsDelta0 := by
  cases o
  · exact rp_erase_delta_l ..
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rp_erase_delta_l ..))))

theoremₛ rp_trim_l : Rp_trim_d true x y W ↔
    ∃ p q w, KPair_d M x p w ∧ KPair_d M y q w ∧ Rp_erase_d p q W := by
  constructor
  · rintro ⟨_,_,p,_,_,_,w,_,pw,_,_,q,_,qw,ins⟩
    exact ⟨p,q,w,pw,qw,ins⟩
  rintro ⟨p,q,w,pw,qw,ins⟩
  haveₛ⟨a,ax,pa⟩ := (kpair_union_l M pw _).mpr (.inl rfl)
  haveₛ⟨b,bx,wb⟩ := (kpair_union_l M pw _).mpr (.inr rfl)
  haveₛ⟨c,cy,qc⟩ := (kpair_union_l M qw _).mpr (.inl rfl)
  exact ⟨a,ax,p,pa,b,bx,w,wb,pw,c,cy,q,qc,qw,ins⟩


theoremₛ Rp_erase_d.default_l (k : M.Models KP) (tr : M.TransitiveSet X)
    (cl : Rd_closed_d X) (qx : M.mem q X) (ux : M.mem u X)
    (erase : Rp_erase_d q p W) {g : Ru_kind M} :
    Rp_default_d X g p u ↔
      ∃ v, M.mem v X ∧ Rp_default_d X g q v ∧ Rp_trim_d g.uses_table v u W := by
  cases g with
  | one =>
    change u = p ↔ ∃ v, M.mem v X ∧ v = q ∧ Rp_erase_d v u W
    exact ⟨fun e => ⟨q,qx,rfl,e.symm ▸ erase⟩,fun ⟨_,_,e,hit⟩ =>
      Rp_erase_d.unique_l k.1 (e ▸ hit) erase⟩
  | step _ _ _ _ =>
    constructor
    · rintro ⟨w,input,pw⟩
      haveₛ⟨v,vx,qw⟩ := cl.pair_l k qx (pw.mem_l M tr ux).2
      exact ⟨v,vx,⟨w,input,qw⟩,rp_trim_l.mpr ⟨q,p,w,qw,pw,erase⟩⟩
    rintro ⟨v,_,⟨w,input,qw⟩,hit⟩
    haveₛ⟨_,r,_,tag,rw,cut⟩ := rp_trim_l.mp hit
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qw tag
    exact ⟨w,input,cut.unique_l k.1 erase ▸ rw⟩

end YesMetaZFC.SetTheory.InnerModel
