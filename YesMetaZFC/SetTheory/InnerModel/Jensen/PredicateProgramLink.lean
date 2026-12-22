import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestHullImage

/-! # 运算图在目标闭集上的交换

配对和复合只需比较闭集内实际调用的输入。最小选值要比较所有更早的候选，
因此在这一步才用到前一级的全域交换。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {C D E θ m Q V J K' O I' g x y z w p q u v : M.Domain}

namespace Ra_link_d

include Z in
theoremₛ id_l (a : Ra_id_graph_d X F) (b : Ra_id_graph_d Y G) :
    Ra_link_d j U F G := by
  intro x y u v xy _ xu yv
  obtain rfl := (fn0_function_l k a.1).1.2 x x u (a.2 _ (a.1.bound_l xu).1) xu
  exact (fn0_function_l k b.1).1.2 y y v (b.2 _ (b.1.bound_l yv).1) yv ▸ xy

include Z in
theoremₛ comp_l (hf : Fn0_d X X F) (hg : Fn0_d X X G) (ht : Fn0_d X X T)
    (hf' : Fn0_d Y Y H) (hg' : Fn0_d Y Y J) (ht' : Fn0_d Y Y V)
    (left : Ra_link_d j U F H) (right : Ra_link_d j U G J)
    (keep : ∀ y, M.mem y U → ∀ z, Rd_entry_d y z H → M.mem z U)
    (src : ∀ ⦃x a z⦄, Rd_entry_d x a F → Rd_entry_d a z G → Rd_entry_d x z T)
    (dst : ∀ ⦃x a z⦄, Rd_entry_d x a H → Rd_entry_d a z J → Rd_entry_d x z V) :
    Ra_link_d j U T V := by
  intro x y u v xy yu xu yv
  obtain_dep ⟨a,ax,xa⟩ := hf.2.1 x (ht.bound_l xu).1
  obtain_dep ⟨b,by',yb⟩ := hf'.2.1 y (ht'.bound_l yv).1
  obtain_dep ⟨z,_,az⟩ := hg.2.1 a ax
  obtain_dep ⟨w,_,bw⟩ := hg'.2.1 b by'
  obtain rfl := (fn0_function_l k ht).1.2 x z u (src xa az) xu
  obtain rfl := (fn0_function_l k ht').1.2 y w v (dst yb bw) yv
  exact right a b _ _ (left x y a b xy yu xa yb) (keep _ yu _ yb) az bw

end Ra_link_d

namespace Spred_s0map_d
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

theoremₛ coord_link_l {left} (src : Ra_coord_graph_d left X F) (dst : Ra_coord_graph_d left Y G) :
    Ra_link_d j U F G := by
  intro x a y b xa _ xy ab
  obtain_dep ⟨v,_,yv⟩ := f.inject.1.2.2 y (src.1.bound_l xy).2
  suffices v = b from this ▸ yv
  apply Ra_coord_d.unique_l _ (dst.2 _ _ ab)
  rcases src.2 _ _ xy with ⟨z,zx,pair⟩ | ⟨bad,rfl⟩
  · obtain_dep ⟨w,wy,zw⟩ := f.inject.1.2.2 z zx
    refine .inl ⟨w,wy,?_⟩
    cases left
    · exact (f.kpair_l k sx sy tx ty zw yv xa).mp pair
    · exact (f.kpair_l k sx sy tx ty yv zw xa).mp pair
  · refine .inr ⟨?_,f.inject.1.1.2 _ _ _ yv xa⟩
    rintro ⟨_,_,tag⟩
    obtain_dep ⟨_,_,_,_,pair⟩ := f.kpair_preimage_l k sx sy tx ty xa tag
    exact bad ⟨_,_,pair⟩

theoremₛ zip_link_l (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (hf : Fn0_d X X F) (hg : Fn0_d X X G) (ht : Fn0_d X X T)
    (hf' : Fn0_d Y Y H) (hg' : Fn0_d Y Y J) (ht' : Fn0_d Y Y V)
    (left : Ra_link_d j U F H) (right : Ra_link_d j U G J)
    (src : ∀ ⦃x a b p⦄, Rd_entry_d x a F → Rd_entry_d x b G → KPair_d M p a b → Rd_entry_d x p T)
    (dst : ∀ ⦃x a b p⦄, Rd_entry_d x a H → Rd_entry_d x b J → KPair_d M p a b → Rd_entry_d x p V) :
    Ra_link_d j U T V := by
  intro x y u v xy yu xu yv
  obtain_dep ⟨a,ax,xa⟩ := hf.2.1 x (ht.bound_l xu).1
  obtain_dep ⟨b,bx,xb⟩ := hg.2.1 x (ht.bound_l xu).1
  obtain_dep ⟨z,zy,yz⟩ := hf'.2.1 y (ht'.bound_l yv).1
  obtain_dep ⟨w,wy,yw⟩ := hg'.2.1 y (ht'.bound_l yv).1
  obtain_dep ⟨p,px,ab⟩ := cx.pair_l k ax bx
  obtain_dep ⟨q,_,zw⟩ := cy.pair_l k zy wy
  obtain rfl := (fn0_function_l k ht).1.2 x p u (src xa xb ab) xu
  obtain rfl := (fn0_function_l k ht').1.2 y q v (dst yz yw zw) yv
  obtain_dep ⟨r,_,pr⟩ := f.inject.1.2.2 _ px
  have rw := (f.kpair_l k sx sy tx ty (left _ _ _ _ xy yu xa yz) (right _ _ _ _ xy yu xb yw) pr).mp ab
  exact kpair_unique_l M Z.1 rw zw ▸ pr

/-- 成功时从单点回答读出见证，失败时只需排除源端的成功。 -/
theoremₛ answer_link_l {D E : M.Domain → Prop} (cl : Rd_closed_d U)
    (ran : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (ux : M.mem u X) (vu : M.mem v U) (src : Ra_answer_d X u D) (dst : Ra_answer_d Y v E)
    (left : ∀ ⦃a b⦄, M.mem a X → M.mem b X → D a → D b → a = b)
    (right : ∀ ⦃a b⦄, M.mem a Y → M.mem b Y → E a → E b → a = b)
    (back : ∀ ⦃a b⦄, Rd_entry_d a b j → E b → D a)
    (some : ∀ a, M.mem a X → D a → ∃ b, M.mem b Y ∧ E b) : Rd_entry_d u v j := by
  have one z w (zu : M.mem z u) (wu : M.mem w u) :=
    left ((src z).mp zu).1 ((src w).mp wu).1 ((src z).mp zu).2 ((src w).mp wu).2
  have pull b (bv : M.mem b v) : ∃ a, M.mem a u ∧ Rd_entry_d a b j := by
    obtain ⟨by',eb⟩ := (dst b).mp bv
    obtain_dep ⟨a,ab⟩ := ran b (cl.of_singleton_l vu (dst.success_l right by' eb))
    exact ⟨a,(src a).mpr ⟨f.inject.1.input_mem_of_pairMember ab,back ab eb⟩,ab⟩
  obtain_dep ⟨w,_,uw⟩ := f.inject.1.2.2 u ux
  suffices v = w from this.symm ▸ uw
  apply Z.1.eq_of_same_members
  intro b
  rw [f.subsingleton_l k sx sy tx ty uw one b]
  refine ⟨pull b,?_⟩
  rintro ⟨a,au,ab⟩
  obtain_dep ⟨z,zy,hit⟩ := some a ((src a).mp au).1 ((src a).mp au).2
  have zv := (dst z).mpr ⟨zy,hit⟩
  obtain_dep ⟨a',au',az⟩ := pull z zv
  obtain rfl := one a' a au' au
  exact f.inject.1.1.2 _ _ _ az ab ▸ zv

theoremₛ min_link_l (cx : Rd_closed_d X) (cu : Rd_closed_d U)
    (ran : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (wx : M.IsSetCodedWellOrder I L X) (wy : M.IsSetCodedWellOrder I P Y)
    (ord : ∀ ⦃x y u v⦄, Rd_entry_d x u j → Rd_entry_d y v j → (Rd_entry_d x y L ↔ Rd_entry_d u v P))
    (hf : Fn0_d X X F) (hg : Fn0_d Y Y G) (comm : Ra_comm_d j F G)
    (src : Ra_mgraph_d X L F H) (dst : Ra_mgraph_d Y P G T)
    (keep : ∀ y, M.mem y U → ∀ z, Rd_entry_d y z T → M.mem z U) : Ra_link_d j U H T := by
  intro x y u v xy yu xu yv
  have pos {a b} (ab : Rd_entry_d a b j) := f.pos_l k sx sy tx ty cx
    (fn0_function_l k hf) (fn0_function_l k hg) comm xy ab
  apply f.answer_link_l Z sx sy tx ty cu ran (src.1.bound_l xu).2 (keep y yu v yv)
    (D := Ra_win_d X L F x) (E := Ra_win_d Y P G y) (src.2 x u xu) (dst.2 y v yv)
    (fun _ _ => Ra_win_d.unique_l k wx) (fun _ _ => Ra_win_d.unique_l k wy)
  · intro a b ab win
    refine ⟨(pos ab).mpr win.1,?_⟩
    intro z zx za hit
    obtain_dep ⟨w,wy,zw⟩ := f.inject.1.2.2 z zx
    exact win.2 w wy ((ord zw ab).mp za) ((pos zw).mp hit)
  · intro a ax win
    obtain_dep ⟨b,by',ab⟩ := f.inject.1.2.2 a ax
    exact (ra_win_iff_l Z wy).mpr ⟨b,by',(pos ab).mp win.1⟩

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
