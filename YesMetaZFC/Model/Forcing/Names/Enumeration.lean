import YesMetaZFC.Model.Forcing.Atomic.Truth

/-! # 实际名称求值的外部枚举 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory
universe u v
variable {M : Structure.{u}}

/-- 给定地面的外部枚举，按名称的唯一实际求值枚举解释扩张。
    不合法的名称取解释域的任一默认值，所有合法值都由原名字命中。 -/
theoremₛ val_enumerated_l (wf : WellFounded M.mem) (sl : Setlike_d.{u,v} M)
    (B : M.Domain) (empty : ∃ t, Name_d M B t) (U : M.Domain → Prop)
    (e : Nat → M.Domain) (onto : Function.Surjective e) :
    ∃ f : Nat → (ext_structure_l (name_domain_l M wf sl B empty) U).Domain, Function.Surjective f := by
  classical
  let E := ext_structure_l (name_domain_l M wf sl B empty) U
  have pick (t : M.Domain) : ∃ y : E.Domain, Name_d M B t → Val_d M B U t y.val := by
    by_cases h : Name_d M B t
    · obtain_dep ⟨x,eval,_⟩ := val_exists_unique_l M wf sl B U h
      exact ⟨⟨x,(ext_iff_l M wf sl B empty U x).mpr ⟨t,eval⟩⟩,fun _ => eval⟩
    · obtain ⟨x⟩ := E.nonempty
      exact ⟨x,fun n => (h n).elim⟩
  obtain ⟨f,read⟩ := Classical.axiomOfChoice pick
  refine ⟨f ∘ e,fun x => ?_⟩
  obtain ⟨t,v⟩ := (ext_iff_l M wf sl B empty U x.val).mp x.property
  obtain ⟨n,rfl⟩ := onto t
  have name : Name_d M B (e n) := v.elim fun _ h => h.1.1
  exact ⟨n,Subtype.ext (val_unique_l (read (e n) name) v)⟩

end YesMetaZFC.Model.Forcing.Internal
