import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePreimage

/-! # 反射表的测试域和共同赋值向外传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω d μ V U E C : M.Domain}

theoremₛ Ek_table_d.image_l (table : Ek_table_d ω d μ V U E) :
    Ek_table_d (e ω) (e d) (e μ) (e V) (e U) (e E) := by
  haveₛ⟨P,Q,p,q,fn⟩ := table
  exact ⟨e P,e Q,p.image_l k l e ei full,q.image_l k l e ei full,by transferₛ from fn via e⟩

theoremₛ Ek_typed_d.image_l (typed : Ek_typed_d ω d μ E) :
    Ek_typed_d (e ω) (e d) (e μ) (e E) := by
  intro n nw A B ab ar
  haveₛ⟨m,mw,rfl⟩ := (full _ _).mp nw
  haveₛ⟨X,Y,xy,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ab
  have old : Eg_arity_d d m X := by transferₛ from ar via e using [eg_arity_delta_l]
  transferₛ from (typed _ mw _ _ xy old) via e using [eg_arity_delta_l]

/-- 数列和位置串都在给定集合 C 中量化。先还原它们，再逐项送出测试列。
对方送回的赋值也在 C 中，故只需在原模型解一次。 -/
theoremₛ Ek_countable_d.image_l (cnt : Ek_countable_d ω d μ C C E) :
    Ek_countable_d (e ω) (e d) (e μ) (e C) (e C) (e E) := by
  have mem {a b : M.Domain} := KP.kp_mem_image_l e ei full (x := a) (a := b)
  intro B Q tests pos
  haveₛ⟨A,_,rfl⟩ := (full _ _).mp tests.1
  haveₛ⟨P,pc,rfl⟩ := (full _ _).mp pos.1
  have old : Ek_positions_d ω C P := by
    refine ⟨pc,by transferₛ from pos.2.1 via e,?_⟩
    intro i p ip
    transferₛ from (pos.2.2 _ _ (KP.kp_edge_image_l k l e ei full ip)) via e using [eg_tuple_delta_l]
  haveₛ⟨_,D,ds,send,back⟩ := cnt _ _ ((ek_list_image_l k l e ei full).mpr tests) old
  refine ⟨pos,e D,(ek_list_image_l k l e ei full).mp ds,?_,?_⟩
  · intro i X Y ix iy
    haveₛ⟨m,R,mr,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ix
    haveₛ⟨n,S,ns,eq,rfl⟩ := image_entry_pull_l k l.1 e ei full iy
    obtain rfl := ei eq
    exact KP.kp_edge_image_l k l e ei full (send _ _ _ mr ns)
  intro f fc sol
  haveₛ⟨u,uc,rfl⟩ := (full _ _).mp fc
  haveₛ⟨g,gc,answer⟩ := back _ uc ((ek_solution_image_l k l e ei full old).mpr sol)
  exact ⟨e g,mem.mpr gc,(ek_solution_image_l k l e ei full old).mp answer⟩

end YesMetaZFC.SetTheory.LargeCardinal
