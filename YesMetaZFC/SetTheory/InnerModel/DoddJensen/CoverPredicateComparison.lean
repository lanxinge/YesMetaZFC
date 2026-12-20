import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateSupport

/-! # 不同定义域上的比较表

在原来的矩形上比较。延长到共同的低界不会改变真值，故可直接使用
单一支撑上的合成、对称性和外延性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v δ G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {x y z : Dj_gap_term_m η X r} {p q : Dj_term_m G δ}
  {P : M.Domain → M.Domain → Prop}

/-- 一个在目标坐标上命中的低表，逐点保证所问的关系。 -/
defₛ Dj_gap_term_m.test (x y : Dj_gap_term_m η X r) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∃ E F, Rd_entry_d E F r ∧ Rd_entry_d x.pt y.pt F ∧ ∀ ⦃i j⦄,
    Rd_entry_d i j E → Dj_apply_d x.fn y.fn P i j

variable (e : Extensional M) in
private set_predicate Dj_rect_d / dj_rect_m (D B E H) in M using e :=
  ⟪∀ i ∈ D, ∀ j ∈ B, rd_entry0_sat_l(i,j,E) → rd_entry0_sat_l(i,j,H)⟫

private theoremₛ dj_rect_delta_l {d} (D B E H : Term d) : (dj_rect_m D B E H).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

namespace Dj_frame_d
variable (w : Dj_frame_d k v L δ N r)
include w

/-- 在小层中将表截到 D × B，像表在 r(D) × r(B) 上与原像表一致。 -/
theoremₛ rectangle_l {D B D' B' E F} (dd' : Rd_entry_d D D' r) (bb' : Rd_entry_d B B' r)
    (ef : Rd_entry_d E F r) :
    ∃ H K, Rd_entry_d H K r ∧
      (∀ i j, Rd_entry_d i j H ↔ M.mem i D ∧ M.mem j B ∧ Rd_entry_d i j E) ∧
      (∀ i, M.mem i D' → ∀ j, M.mem j B' → (Rd_entry_d i j F ↔ Rd_entry_d i j K)) := by
  have fn := w.inject.1
  obtain_dep ⟨Q,ql,prod⟩ := ja_prod_l k w.closed
    (fn.input_mem_of_pairMember dd') (fn.input_mem_of_pairMember bb')
  obtainₛ H,cut := ⟪p ∈ E | p ∈ Q⟫
  have hl := (w.closed.with_pred_l k ql).2 E (fn.input_mem_of_pairMember ef) H (ra_cut_iff_l.mpr cut)
  obtain_dep ⟨K,_,hk⟩ := fn.2.2 H hl
  have rect i j : Rd_entry_d i j H ↔ M.mem i D ∧ M.mem j B ∧ Rd_entry_d i j E := by
    constructor
    · rintro ⟨p,tag,ph⟩
      obtain ⟨pe,pq⟩ := (cut p).mp ph
      obtain_dep ⟨u,ud,b,hb,tag'⟩ := (prod p).mp pq
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨ud,hb,p,tag,pe⟩
    · rintro ⟨id',jb,p,tag,pe⟩
      exact ⟨p,tag,(cut p).mpr ⟨pe,(prod p).mpr ⟨i,id',j,jb,tag⟩⟩⟩
  have a : Dj_rect_d D B E H := fun i id' j jb ij => (rect i j).mpr ⟨id',jb,ij⟩
  have b : Dj_rect_d D B H E := fun i _ j _ ij => ((rect i j).mp ij).2.2
  have a' : Dj_rect_d D' B' F K := by
    transferₛ from a via w.delta using [dd',bb',ef,hk,dj_rect_delta_l]
  have b' : Dj_rect_d D' B' K F := by
    transferₛ from b via w.delta using [dd',bb',hk,ef,dj_rect_delta_l]
  exact ⟨H,K,hk,rect,fun i hi j hj => ⟨a' i hi j hj,b' i hi j hj⟩⟩

/-- 式 (5.1)。任取原矩形上的精确比较表，判定只读取它的像。 -/
theoremₛ rect_read_l {E F} (ef : Rd_entry_d E F r)
    (table : ∀ i j, Rd_entry_d i j E ↔ Dj_apply_d x.fn y.fn P i j) :
    x.test y P ↔ Rd_entry_d x.pt y.pt F := by
  refine ⟨?_,fun h => ⟨E,F,ef,h,fun i j => (table i j).mp⟩⟩
  rintro ⟨H,K,hk,hit,yes⟩
  have sub : Dj_rect_d x.dom y.dom H E := fun i _ j _ ij => (table i j).mpr (yes ij)
  have sub' : Dj_rect_d x.image y.image K F := by
    transferₛ from sub via w.delta using [x.move,y.move,hk,ef,dj_rect_delta_l]
  exact sub' x.pt x.index y.pt y.index hit

end Dj_frame_d

namespace Dj_ext_d
variable (w : Dj_ext_d k v L δ δ N r X G)
include w

private theoremₛ row_l (xp : x.pads p) {i} (hi : M.mem i x.dom) :
    M.mem i v ∧ ∀ ⦃t⦄, Rd_entry_d i t p.fn → Rd_entry_d i t x.fn := by
  obtain_dep ⟨s,_,is'⟩ := x.graph.2.1 i hi
  have f := fn0_function_l k (w.functions _ p.member)
  exact ⟨f.input_mem_of_pairMember (xp.2 is'),fun t it => f.1.2 i s t (xp.2 is') it ▸ is'⟩

/-- 对任何逐点关系，补值前后给出完全相同的双坐标测试。 -/
theoremₛ test_iff_l (xp) (yq : y.pads q) :
    x.test y P ↔ p.test q v r P := by
  constructor
  · rintro ⟨E,F,ef,hit,yes⟩
    refine ⟨E,F,ef,xp.1 ▸ yq.1 ▸ hit,fun i _ j _ ij => ?_⟩
    obtain_dep ⟨a,b,ia,jb,h⟩ := yes ij
    exact ⟨a,b,xp.2 ia,yq.2 jb,h⟩
  · rintro ⟨E,F,ef,hit,yes⟩
    obtain_dep ⟨H,K,hk,rect,keep⟩ := w.rectangle_l Z x.move y.move ef
    have h := (keep x.pt x.index y.pt y.index).mp (xp.1.symm ▸ yq.1.symm ▸ hit)
    refine ⟨H,K,hk,h,?_⟩
    intro i j ij
    obtain ⟨ix,jy,e⟩ := (rect i j).mp ij
    obtain ⟨iv,back⟩ := w.row_l Z xp ix
    obtain ⟨jv,back'⟩ := w.row_l Z yq jy
    obtain_dep ⟨a,b,ia,jb,z⟩ := yes i iv j jv e
    exact ⟨a,b,back ia,back' jb,z⟩

/-- 从共同界上的矩阵提取原矩形上的精确表。 -/
theoremₛ matrix_l (xp yq) (mat : Dj_matrix_in_d v L (Dj_apply_d p.fn q.fn P)) :
    ∃ E F, M.mem E L ∧ Rd_entry_d E F r ∧
      (∀ i j, Rd_entry_d i j E ↔ Dj_apply_d x.fn y.fn P i j) ∧
      (x.test y P ↔ Rd_entry_d x.pt y.pt F) := by
  obtain_dep ⟨H,hl,read⟩ := mat
  obtain_dep ⟨K,_,hk⟩ := w.inject.1.2.2 H hl
  obtain_dep ⟨E,F,ef,rect,_⟩ := w.rectangle_l Z x.move y.move hk
  have table i j : Rd_entry_d i j E ↔ Dj_apply_d x.fn y.fn P i j := by
    rw [rect i j]
    constructor
    · rintro ⟨ix,jy,ij⟩
      obtain ⟨iv,back⟩ := w.row_l Z xp ix
      obtain ⟨jv,back'⟩ := w.row_l Z yq jy
      obtain_dep ⟨a,b,ia,jb,val⟩ := (read i iv j jv).mp ij
      exact ⟨a,b,back ia,back' jb,val⟩
    · rintro ⟨a,b,ia,jb,val⟩
      have iv := ((w.functions _ p.member).bound_l (xp.2 ia)).1
      have jv := ((w.functions _ q.member).bound_l (yq.2 jb)).1
      exact ⟨(x.graph.bound_l ia).1,(y.graph.bound_l jb).1,
        (read i iv j jv).mpr ⟨a,b,xp.2 ia,yq.2 jb,val⟩⟩
  exact ⟨E,F,w.inject.1.input_mem_of_pairMember ef,ef,table,w.rect_read_l Z ef table⟩

end Dj_ext_d
namespace Dj_gap_map_d
variable (m : Dj_gap_map_d k ω R η L a X Y N r)
include m

theoremₛ pair_l (x y : Dj_gap_term_m η X r) :
    ∃ v δ G, M.mem v η ∧ Dj_window_d k v L δ N r X G ∧
      ∃ p q : Dj_term_m G δ, x.pads p ∧ y.pads q := by
  obtain_dep ⟨v,ve,lv,xv,yv⟩ := ja_inner_limit_pair_l Z (m.limit_l Z) m.source m.height x.low y.low
  obtain_dep ⟨δ,G,w⟩ := m.window_l Z ve lv
  obtain_dep ⟨p,xp⟩ := w.pad_l Z x xv lv
  obtain_dep ⟨q,yq⟩ := w.pad_l Z y yv lv
  exact ⟨v,δ,G,ve,w,p,q,xp,yq⟩

/-- 对定义域可不同的两个代表，等号和隶属表均在 L 中。
只将比较表送入目标，不要求函数属于 L。 -/
theoremₛ compare_l (x y : Dj_gap_term_m η X r) (atom : P = Eq ∨ P = M.mem) :
    ∃ E F, M.mem E L ∧ Rd_entry_d E F r ∧
      (∀ i j, Rd_entry_d i j E ↔ Dj_apply_d x.fn y.fn P i j) ∧
      (x.test y P ↔ Rd_entry_d x.pt y.pt F) := by
  obtain_dep ⟨_,_,_,_,w,p,q,xp,yq⟩ := m.pair_l Z x y
  apply w.matrix_l Z xp yq
  rcases atom with rfl | rfl
  · exact w.equal _ _ p.member q.member
  · exact w.member _ _ p.member q.member

theoremₛ symm_l (xy : x.test y Eq) : y.test x Eq := by
  obtain_dep ⟨_,_,_,_,w,_,_,xp,yq⟩ := m.pair_l Z x y
  exact (w.test_iff_l Z yq xp).mpr (w.symm_l Z ((w.test_iff_l Z xp yq).mp xy))

/-- 等号可以在隶属关系的任意一侧替换。三者一次延长到共同界。 -/
theoremₛ subst_l (xy) (z : Dj_gap_term_m η X r) :
    (z.test x M.mem ↔ z.test y M.mem) ∧ (x.test z M.mem ↔ y.test z M.mem) := by
  let d : Fin 3 → M.Domain := Fin.cases x.dom (Fin.cases y.dom (fun _ => z.dom))
  obtain_dep ⟨v,ve,lv,low⟩ := m.bound_l Z d (Fin.cases x.low (Fin.cases y.low (fun _ => z.low)))
  obtain_dep ⟨δ,G,w⟩ := m.window_l Z ve lv
  obtain_dep ⟨p,xp⟩ := w.pad_l Z x (low 0) lv
  obtain_dep ⟨q,yq⟩ := w.pad_l Z y (low 1) lv
  obtain_dep ⟨t,zt⟩ := w.pad_l Z z (low 2) lv
  have pq := (w.test_iff_l Z xp yq).mp xy
  have qp := w.symm_l Z pq
  rw [w.test_iff_l Z zt xp,w.test_iff_l Z zt yq,w.test_iff_l Z xp zt,w.test_iff_l Z yq zt]
  have mem (s t : Dj_term_m G δ) := w.member _ _ s.member t.member
  exact ⟨⟨fun tp => w.compose_l Z tp pq (mem t q) (fun _ _ _ h e => e ▸ h),
    fun tq => w.compose_l Z tq qp (mem t p) (fun _ _ _ h e => e ▸ h)⟩,
    ⟨fun pt => w.compose_l Z qp pt (mem q t) (fun _ _ _ e h => e.symm ▸ h),
    fun qt => w.compose_l Z pq qt (mem p t) (fun _ _ _ e h => e.symm ▸ h)⟩⟩

/-- 不同支撑的代表具有相同的成员，当且仅当相等表在这两个坐标上命中。 -/
theoremₛ ext_iff_l (x y : Dj_gap_term_m η X r) :
    x.test y Eq ↔ ∀ z : Dj_gap_term_m η X r, z.test x M.mem ↔ z.test y M.mem := by
  refine ⟨fun h z => (m.subst_l Z h z).1,fun eq => ?_⟩
  obtain_dep ⟨v,δ,G,ve,w,p,q,xp,yq⟩ := m.pair_l Z x y
  apply (w.test_iff_l Z xp yq).mpr
  apply w.ext_l Z w.project w.distinguish
  intro t
  let z : Dj_gap_term_m η X r :=
    ⟨v,δ,t.fn,t.pt,ve,w.move,t.index,((w.pool.2 _).mp t.member).2,w.functions _ t.member⟩
  have zt : z.pads t := ⟨rfl,fun _ _ h => h⟩
  exact (w.test_iff_l Z zt xp).symm.trans ((eq z).trans (w.test_iff_l Z zt yq))

end Dj_gap_map_d
end YesMetaZFC.SetTheory.InnerModel
