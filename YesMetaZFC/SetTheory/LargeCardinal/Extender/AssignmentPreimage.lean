import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableCountable
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 传递模型中的可数共同赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include k l ei full
variable {ω X Y j d f g i x a r A V n t h D q p u μ E : M.Domain}
variable {B C Q s m : M.Domain}

/-- 隶属满映射不增加旧集合中的关系条目。先在两边匹配所有行，
再逐项读位置串，末端的共同赋值始终取自指定载体。 -/
theoremₛ ek_list_image_l : Ek_list_d ω d V B ↔ Ek_list_d (e ω) (e d) (e V) (e B) := by
  have sub {A : M.Domain} : (∀ t, M.mem t A → Eg_tuple_d ω d t) ↔
      (∀ t, N.mem t (e A) → Eg_tuple_d (e ω) (e d) t) := by
    constructor
    · intro h t ta
      haveₛ⟨s,sa,rfl⟩ := (full _ _).mp ta
      transferₛ from (h _ sa) via e using [eg_tuple_delta_l]
    intro h t ta
    transferₛ from (h _ ((KP.kp_mem_image_l e ei full).mpr ta)) via e using [eg_tuple_delta_l]
  constructor
  · rintro ⟨bv,fb,words⟩
    refine ⟨(KP.kp_mem_image_l e ei full).mpr bv,by transferₛ from fb via e,?_⟩
    intro i A ia
    haveₛ⟨j,X,jx,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ia
    exact sub.mp (words _ _ jx)
  rintro ⟨bv,fb,words⟩
  refine ⟨(KP.kp_mem_image_l e ei full).mp bv,by transferₛ from fb via e,?_⟩
  intro i A ia
  exact sub.mpr (words _ _ (KP.kp_edge_image_l k l e ei full ia))

private theoremₛ ek_positions_image_l (pos : Ek_positions_d ω V Q) :
    Ek_positions_d (e ω) (e V) (e Q) := by
  refine ⟨(KP.kp_mem_image_l e ei full).mpr pos.1,by transferₛ from pos.2.1 via e,?_⟩
  intro i q iq
  haveₛ⟨j,r,jr,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full iq
  transferₛ from (pos.2.2 _ _ jr) via e using [eg_tuple_delta_l]

/-- 位置串在旧模型中已经给出了唯一元数。外部解中的长度见证由此可拉回，
而每个命中的列必在对应的测试行中。 -/
theoremₛ ek_solution_image_l (pos : Ek_positions_d ω V Q) :
    Ek_solution_d ω d B Q f ↔ Ek_solution_d (e ω) (e d) (e B) (e Q) (e f) := by
  have mem {x a : M.Domain} := KP.kp_mem_image_l e ei full (x := x) (a := a)
  constructor
  · rintro ⟨ff,hit⟩
    refine ⟨by transferₛ from ff via e,?_⟩
    intro i A q ia iq
    haveₛ⟨j,X,jx,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei full ia
    haveₛ⟨r,p,rp,eq,rfl⟩ := image_entry_pull_l k l.1 e ei full iq
    obtain rfl := ei eq
    haveₛ⟨n,t,fn,tx,cp⟩ := hit _ _ _ jx rp
    exact ⟨e n,e t,by transferₛ from fn via e,mem.mpr tx,by transferₛ from cp via e⟩
  rintro ⟨ff,hit⟩
  refine ⟨by transferₛ from ff via e,?_⟩
  intro i X q ix iq
  haveₛ⟨n,_,fn⟩ := pos.2.2 _ _ iq
  haveₛ⟨m,s,fm,sx,cp⟩ := hit _ _ _ (KP.kp_edge_image_l k l e ei full ix)
    (KP.kp_edge_image_l k l e ei full iq)
  have img : Fn0_d (e n) (e ω) (e q) := by transferₛ from fn via e
  obtain rfl := fm.domain_eq_l l.1 img
  haveₛ⟨t,tx,rfl⟩ := (full _ _).mp sx
  exact ⟨n,t,fn,tx,by transferₛ from cp via e⟩

/-- 不要求旧模型含有全部外部可数序列。源测试、位置串、像测试及解都在
各自的载体里。两个载体相同时，位置串无需换模型。 -/
theoremₛ Ek_countable_d.preimage_l (cnt : Ek_countable_d (e ω) (e d) (e μ) (e C) (e C) (e E)) :
    Ek_countable_d ω d μ C C E := by
  intro B Q tests pos
  haveₛ⟨_,D,ds,send,back⟩ := cnt _ _ ((ek_list_image_l k l e ei full).mp tests)
    (ek_positions_image_l k l e ei full pos)
  haveₛ⟨A,_,rfl⟩ := (full _ _).mp ds.1
  refine ⟨pos,A,(ek_list_image_l k l e ei full).mpr ds,?_,?_⟩
  · intro i X Y ix iy
    have xy := send _ _ _ (KP.kp_edge_image_l k l e ei full ix) (KP.kp_edge_image_l k l e ei full iy)
    transferₛ from xy via e reading rd_entry0_sat_l
  intro f fc sol
  haveₛ⟨u,uc,answer⟩ := back _ ((KP.kp_mem_image_l e ei full).mpr fc)
    ((ek_solution_image_l k l e ei full pos).mp sol)
  haveₛ⟨g,gc,rfl⟩ := (full _ _).mp uc
  exact ⟨g,gc,(ek_solution_image_l k l e ei full pos).mpr answer⟩

end YesMetaZFC.SetTheory.LargeCardinal
