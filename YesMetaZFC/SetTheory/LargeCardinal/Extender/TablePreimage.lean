import YesMetaZFC.SetTheory.LargeCardinal.Extender.AssignmentPreimage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTest

/-! # 反射表的测试域与截面向下绝对
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω X Y S d P x a r A V n t h H D q p v w μ E : M.Domain}
variable {B Q U m : M.Domain}

/-- 所有测试均被给定的载体界住，故内外模型收集的测试域相同。 -/
theoremₛ Ek_tests_d.image_l (p : Ek_tests_d ω d V P) :
    Ek_tests_d (e ω) (e d) (e V) (e P) := by
  have same {X : M.Domain} : Ek_test_d ω d V X ↔ Ek_test_d (e ω) (e d) (e V) (e X) := by
    have delta {m} (w d v x : Term m) : (ek_test_m w d v x).IsDelta0 :=
      .conj (.mem ..) (.forallMem _ (eg_tuple_delta_l ..))
    transferₛ via e using [delta] reading ek_test_sat_l
  intro X
  constructor
  · intro xp
    haveₛ⟨x,h,rfl⟩ := (full _ _).mp xp
    exact same.mp ((p _).mp h)
  intro test
  haveₛ⟨x,_,rfl⟩ := (full _ _).mp test.1
  exact (KP.kp_mem_image_l e ei full).mpr ((p _).mpr (same.mpr test))

theoremₛ Ek_table_d.preimage_l (table : Ek_table_d (e ω) (e d) (e μ) (e V) (e U) (e E)) :
    Ek_table_d ω d μ V U E := by
  haveₛ⟨P,p⟩ := ek_tests_l k ω d V
  haveₛ⟨Q,q⟩ := ek_tests_l k ω μ U
  haveₛ⟨D,S,dom,ran,fn⟩ := table
  obtain rfl := l.1.eq_of_same_members D (e P) fun x => (dom x).trans (p.image_l k l e ei full x).symm
  obtain rfl := l.1.eq_of_same_members S (e Q) fun x => (ran x).trans (q.image_l k l e ei full x).symm
  exact ⟨P,Q,p,q,by transferₛ from fn via e⟩

/-- 序数截面只检验已有坐标，长度见证属于给定的 ω。 -/
private theoremₛ Ek_mark_d.preimage_l (mark : Ek_mark_d (e ω) (e d) (e A) (e X)) :
    Ek_mark_d ω d A X := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  intro t
  refine mem.symm.trans ((mark _).trans ?_)
  constructor
  · rintro ⟨r,rw,fd,fa⟩
    haveₛ⟨n,nw,rfl⟩ := (full _ _).mp rw
    exact ⟨n,nw,by transferₛ from fd via e,by transferₛ from fa via e⟩
  rintro ⟨n,nw,fd,fa⟩
  exact ⟨e n,mem.mpr nw,by transferₛ from fd via e,by transferₛ from fa via e⟩

private theoremₛ Ek_restrict_d.preimage_l (cut : Ek_restrict_d (e ω) (e d) (e A) (e X)) :
    Ek_restrict_d ω d A X := by
  intro t
  refine (KP.kp_mem_image_l e ei full).symm.trans ((cut _).trans
    (and_congr ?_ (KP.kp_mem_image_l e ei full)))
  transferₛ via e using [eg_tuple_delta_l]

/-- 不能仅凭 E 在内部就反射无界的存在量词。两种截面的见证都是 E 的坐标。 -/
theoremₛ Ek_section_d.preimage_l (sec : Ek_section_d (e ω) (e A) (e d) (e μ) (e E)) :
    Ek_section_d ω A d μ E := by
  haveₛ⟨D,H,dh,src,dst⟩ := sec
  haveₛ⟨X,Y,xy,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full dh
  exact ⟨X,Y,xy,src.preimage_l k l e ei full,dst.preimage_l k l e ei full⟩

theoremₛ Ek_relation_d.preimage_l (rel : Ek_relation_d (e ω) (e A) (e d) (e μ) (e E)) :
    Ek_relation_d ω A d μ E := by
  haveₛ⟨D,H,dh,src,dst⟩ := rel
  haveₛ⟨X,Y,xy,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full dh
  exact ⟨X,Y,xy,src.preimage_l k l e ei full,dst.preimage_l k l e ei full⟩

theoremₛ Ek_typed_d.preimage_l (typed : Ek_typed_d (e ω) (e d) (e μ) (e E)) : Ek_typed_d ω d μ E := by
  intro n nw A B ab ar
  have up : Eg_arity_d (e d) (e n) (e A) := by transferₛ from ar via e using [eg_arity_delta_l]
  have out := typed _ ((KP.kp_mem_image_l e ei full).mpr nw) _ _ (KP.kp_edge_image_l k l e ei full ab) up
  transferₛ from out via e using [eg_arity_delta_l]

end YesMetaZFC.SetTheory.LargeCardinal
