import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionLevel

/-! # 内部后继基数层按遗传大小递增
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e d f x y δ h H μ C T U θ : M.Domain}

/-- 每个对象都能在一个内部后继基数层中找到。这里只使用各层自己的谓词。 -/
structure Ek_tower_d (ω δ C : M.Domain) : Prop where
  omega : M.IsOmega ω
  limit : M.IsLimitOrdinal δ
  transitive : M.TransitiveSet C
  height : Ra_height_d δ C
  cover : ∀ x, M.mem x C → ∃ d θ H, Ek_level_d ω C d θ H ∧ M.mem x H

variable (k : M.Models KP)
include k

/-- 塔非空，任取一层的下方基数就严格超过 ω。 -/
theoremₛ Ek_tower_d.omega_lt_l (tower : Ek_tower_d ω δ C) : M.mem ω δ := by
  haveₛ⟨x,xd⟩ := tower.limit.2.1
  haveₛ⟨_,_,_,level,_⟩ := tower.cover _ ((tower.height _).mp xd).1
  exact (tower.height _).mpr ⟨tower.transitive _ level.index.1 _ level.above,tower.omega.isOrdinal k⟩

theoremₛ Ek_level_d.mono_l (left : Ek_level_d ω C d θ H)
    (right : Ek_level_d ω C e μ U) (le : M.MemberSubset d e) : M.MemberSubset H U := by
  intro x xh
  haveₛ⟨T,tc,tr,xt,f,fc,idx⟩ := (left.hereditary _).mp xh
  have inj := (co_inj0_iff_l k).mp idx
  exact (right.hereditary _).mpr ⟨T,tc,tr,xt,f,fc,(co_inj0_iff_l k).mpr
    ⟨inj.1.mono_target_l (kp_pair_l k) le,inj.2⟩⟩

/-- 两个参数总能共同放入实际的后继层。 -/
theoremₛ Ek_tower_d.pair_l (tower : Ek_tower_d ω δ C) (xc : M.mem x C) (yc : M.mem y C) :
    ∃ d θ H, Ek_level_d ω C d θ H ∧ M.mem x H ∧ M.mem y H := by
  haveₛ⟨d,θ,H,left,xh⟩ := tower.cover _ xc
  haveₛ⟨e,μ,U,right,yu⟩ := tower.cover _ yc
  rcases KP.ordinal_trichotomy_l k left.index.2.1 right.index.2.1 with eq | lt | gt
  · subst e
    exact ⟨d,θ,H,left,xh,right.mono_l k left (fun _ h => h) _ yu⟩
  · exact ⟨e,μ,U,right,left.mono_l k right (right.index.2.1.transitive _ lt) _ xh,yu⟩
  exact ⟨d,θ,H,left,xh,right.mono_l k left (left.index.2.1.transitive _ gt) _ yu⟩

theoremₛ Ek_tower_d.above_l (tower : Ek_tower_d ω δ C) (xd : M.mem x δ) :
    ∃ d θ H, Ek_level_d ω C d θ H ∧ M.mem x d ∧ M.mem θ δ := by
  haveₛ⟨_,θ,_,first,xh⟩ := tower.cover _ ((tower.height _).mp xd).1
  have xt := (first.height x).mpr ⟨xh,tower.limit.1.mem xd⟩
  haveₛ⟨d,μ,U,next,tu⟩ := tower.cover _ first.card.1
  have tm := (next.height θ).mpr ⟨tu,first.limit.1⟩
  haveₛ⟨f,fu,idx⟩ := next.numbers θ tm
  refine ⟨d,μ,U,next,?_,(tower.height μ).mpr ⟨next.card.1,next.limit.1⟩⟩
  rcases KP.ordinal_trichotomy_l k first.limit.1 next.index.2.1 with eq | lt | gt
  · exact eq ▸ xt
  · exact next.index.2.1.transitive _ lt _ xt
  exact (first.card.2.2 d gt ⟨f,next.agree.sub _ fu,idx⟩).elim

/-- 三个参数都可以放入同一后继层，故载体满足有限基闭性。 -/
theoremₛ Ek_tower_d.closed_l (tower : Ek_tower_d ω δ C) : Rd_closed_d C := by
  intro r a b c ac bc cc v value
  haveₛ⟨_,_,D,one,ad,bd⟩ := tower.pair_l k ac bc
  haveₛ⟨_,_,W,two,dw,cw⟩ := tower.pair_l k one.mem cc
  have inc := two.transitive _ dw
  exact two.agree.sub _ (two.closed r _ _ _ (inc _ ad) (inc _ bd) cw _ value)

end YesMetaZFC.SetTheory.LargeCardinal
