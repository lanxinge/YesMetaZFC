import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterInsert

/-! # 从参数包唯一读回末位序数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c e R P x a b r n h q p η Q ξ : M.Domain}

variable (e : Extensional M) in
/-- 从扩充后的参数包 q 删去最后一位 ξ，剩下的 p 只含更高位。 -/
set_predicate Rsu_pop_d / rsu_pop_m (q p ξ) in M using e :=
  ⟪∃ a ∈ q, ∃ Q ∈ a, ∃ b ∈ q, ∃ h ∈ b, kpair0_sat_l(q,Q,h) ∧
    ∃ c ∈ p, ∃ P ∈ c, kpair0_sat_l(p,P,h) ∧ Rp_insert_d(Q,P,ξ) ∧ ∀ x ∈ P, ξ ∈ x⟫

theoremₛ rsu_pop_delta_l {n} (q p ξ : Term n) : (rsu_pop_m q p ξ).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rp_insert_delta_l ..) (.forallMem _ (.mem ..))))))

theoremₛ rsu_pop_l : Rsu_pop_d q p ξ ↔ ∃ Q P h,
    KPair_d M q Q h ∧ KPair_d M p P h ∧ Rp_insert_d Q P ξ ∧ ∀ x, M.mem x P → M.mem ξ x := by
  constructor
  · rintro ⟨_,_,Q,_,_,_,h,_,qh,_,_,P,_,ph,ins,high⟩
    exact ⟨Q,P,h,qh,ph,ins,high⟩
  rintro ⟨Q,P,h,qh,ph,ins,high⟩
  haveₛ⟨a,aq,qa⟩ := (kpair_union_l M qh _).mpr (.inl rfl)
  haveₛ⟨b,bq,hb⟩ := (kpair_union_l M qh _).mpr (.inr rfl)
  haveₛ⟨c,cp,pc⟩ := (kpair_union_l M ph _).mpr (.inl rfl)
  exact ⟨a,aq,Q,qa,b,bq,h,hb,qh,c,cp,P,pc,ph,ins,high⟩

theoremₛ Rsu_pop_d.unique_l (k : M.Models KP) (ord : M.IsOrdinal ξ)
    (a : Rsu_pop_d q p ξ) (b : Rsu_pop_d q r η) : p = r ∧ ξ = η := by
  haveₛ⟨Q,P,h,qh,ph,ins,high⟩ := rsu_pop_l.mp a
  haveₛ⟨_,R,_,qh',rh,add,above⟩ := rsu_pop_l.mp b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qh qh'
  have eq : ξ = η := by
    rcases (rp_insert_l.mp add _).mp ins.1 with xr | e
    · rcases (rp_insert_l.mp ins _).mp add.1 with yp | e
      · exact (KP.mem_irrefl_d k _ (ord.transitive _ (above _ xr) _ (high _ yp))).elim
      exact e.symm
    exact e
  subst η
  have same : P = R := by
    refine k.1.eq_of_same_members P R fun x => ⟨fun xp => ?_,fun xr => ?_⟩
    · exact ((rp_insert_l.mp add x).mp (ins.2.1 _ xp)).resolve_right
        (fun e => KP.mem_irrefl_d k _ (e ▸ high x xp))
    exact ((rp_insert_l.mp ins x).mp (add.2.1 _ xr)).resolve_right
      (fun e => KP.mem_irrefl_d k _ (e ▸ above x xr))
  exact ⟨kpair_unique_l M k.1 ph (same.symm ▸ rh),rfl⟩

end YesMetaZFC.SetTheory.InnerModel
