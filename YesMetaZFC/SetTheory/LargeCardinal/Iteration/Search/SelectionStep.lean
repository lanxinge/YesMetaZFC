import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Selected

/-! # 前驱选择在实际后继扩张下保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S j d i x y b r V t h F p u v α β L Q : M.Domain}
variable {T G N ξ T' G' R' O : M.Domain}

variable {O' : M.Domain}
structure Itp_prefix_d (α T O G R T' O' G' R' : M.Domain) : Prop where
  order : ∀ v t, M.mem t α → (Rd_entry_d v t T' ↔ Rd_entry_d v t T)
  models : ∀ i b, Rd_entry_d i b O → Rd_entry_d i b O'
  maps : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f)
  moves : ∀ i p, Rd_entry_d i p R → Rd_entry_d i p R'

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (next : It_tree_d Z ω c β T' O' G' R')
include tree next

section
variable (keep : Itp_prefix_d α T O G R T' O' G' R')
include keep

omit next in
theoremₛ Itp_prefix_d.pred_iff_l (ja : M.mem j α) :
    It_pred_d T' u j ↔ It_pred_d T u j :=
  and_congr_right fun uj => forall_congr' fun v =>
    iff_congr (keep.order v _ ja)
      (or_congr Iff.rfl (keep.order _ _ (tree.diagram.order.ordinal.transitive _ ja _ uj)))

theoremₛ Itp_prefix_d.move_iff_l (ja : M.mem j α) (sj : M.SuccessorOf j r) (p : M.Domain) :
    Rd_entry_d r p R' ↔ Rd_entry_d r p R := by
  haveₛ⟨q,rq⟩ := (tree.move_domain r).mpr ⟨j,ja,sj⟩
  exact ⟨fun e => next.move_function.2 _ _ _ (keep.moves _ _ rq) e ▸ rq,keep.moves _ _⟩

theoremₛ Itp_prefix_d.model_iff_l (va : M.mem v α) (y : M.Domain) :
    Rd_entry_d v y O' ↔ Rd_entry_d v y O := by
  haveₛ⟨b,vb⟩ := (tree.diagram.model_domain _).mp va
  exact ⟨fun e => next.diagram.model_function.2 _ _ _ (keep.models _ _ vb) e ▸ vb,keep.models _ _⟩

theoremₛ Itp_prefix_d.earlier_move_l (xa : M.mem ξ α) (rξ : M.mem r ξ) (p : M.Domain) :
    Rd_entry_d r p R' ↔ Rd_entry_d r p R := by
  have order := tree.diagram.order
  have ox := order.ordinal.mem xa
  haveₛ⟨t,ot,succ⟩ := KP.ordinal_successor_l k (ox.mem rξ)
  have ta := KP.ordinal_mem_transitive_of_subset_l k ot ox
    (fun v vt => ((succ v).mp vt).elim (ox.transitive _ rξ v)
      (fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ rξ)) order.ordinal.transitive xa
  exact keep.move_iff_l Z tree next ta succ p

/-- 旧行的判别只访问所属节点、作用段、后继和这一条边。 -/
theoremₛ Itp_prefix_d.reach_iff_l (xa : M.mem ξ α) (rξ : M.mem r ξ) (x : M.Domain) :
    Itp_reach_d ω T' O' G' R' r x ↔ Itp_reach_d ω T O G R r x := by
  have order := tree.diagram.order
  refine exists_congr fun p => exists_congr fun d => exists_congr fun L => exists_congr fun F => ?_
  rw [keep.earlier_move_l Z tree next xa rξ p]
  apply and_congr_right
  intro rp
  haveₛ⟨t,ta,succ⟩ := (tree.move_domain r).mp ⟨p,rp⟩
  have ra := order.ordinal.transitive _ ta _ succ.predecessor_mem
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · exact exists_congr fun b => exists_congr fun N => exists_congr fun S =>
      and_congr (keep.model_iff_l Z tree next ra _) Iff.rfl
  refine exists_congr fun j => exists_congr fun u => exists_congr fun b =>
    exists_congr fun V => exists_congr fun Q => exists_congr fun h => and_congr_right fun sj => ?_
  obtain rfl := Structure.SuccessorOf.eq Z.1 sj succ
  rw [keep.pred_iff_l Z tree ta]
  exact and_congr_right fun pred => and_congr (keep.model_iff_l Z tree next (order.ordinal.transitive _ ta _ pred.1) _)
    (and_congr Iff.rfl (and_congr (keep.maps _ _ _ ta) Iff.rfl))

theoremₛ Itp_prefix_d.parent_iff_l (ra : M.mem r α) (x u : M.Domain) :
    Itp_parent_d ω T' O' G' R' r x u ↔ Itp_parent_d ω T O G R r x u := by
  have head : (u = r ∨ M.mem u r ∧ Itp_reach_d ω T' O' G' R' u x) ↔
      (u = r ∨ M.mem u r ∧ Itp_reach_d ω T O G R u x) :=
    or_congr Iff.rfl (and_congr_right fun ur => keep.reach_iff_l Z tree next ra ur x)
  unfold Itp_parent_d
  rw [head]
  apply and_congr_right
  intro chosen
  have low : M.MemberSubset u r := chosen.elim (fun eq => eq.symm ▸ fun _ h => h)
    (fun h => (tree.diagram.order.ordinal.mem ra).transitive _ h.1)
  exact forall_congr' fun v => imp_congr_right fun vu =>
    not_congr (keep.reach_iff_l Z tree next ra (low _ vu) x)

theoremₛ Itp_prefix_d.chosen_l (old : Itp_selected_parent_d ω α T O G R)
    (ja : M.mem j α) (succ : M.SuccessorOf j ξ) (pred : It_pred_d T' i j)
    (xp : Rd_entry_d ξ p R') (pay : It_payload_d p d L F) :
    Itp_parent_d ω T' O' G' R' ξ d i :=
  (keep.parent_iff_l Z tree next (tree.diagram.order.ordinal.transitive _ ja _ succ.predecessor_mem) d i).mpr
    (old _ ja _ _ _ _ _ _ succ ((keep.pred_iff_l Z tree ja).mp pred)
      ((keep.move_iff_l Z tree next ja succ p).mp xp) pay)

end

variable (ext : It_extension_d α ξ i T O G R β T' O' G' R')
include ext

omit tree next in
include Z in
theoremₛ It_extension_d.prefix_l : Itp_prefix_d α T O G R T' O' G' R' :=
  ⟨fun v t ta => (ext.2.1 v t).trans (or_iff_left fun h => KP.mem_irrefl_d k α (h.1 ▸ ta)),
    ext.2.2.1,ext.2.2.2.1,ext.2.2.2.2.1⟩

omit next in
theoremₛ It_extension_d.new_pred_l (ia : M.mem i α) : It_pred_d T' i α := by
  refine ⟨ia,fun v => (ext.2.1 v α).trans ?_⟩
  have col : Rd_entry_d v i T' ↔ Rd_entry_d v i T :=
    (ext.2.1 v i).trans (or_iff_left fun h => KP.mem_irrefl_d k α (h.1 ▸ ia))
  rw [col]
  exact ⟨fun h => h.elim
    (fun e => (KP.mem_irrefl_d k _ (tree.diagram.order.bound _ _ e).2).elim) And.right,
    fun h => .inr ⟨rfl,h⟩⟩

/-- 原树已按规则选取。扩张后的树仍按规则选取，当且仅当新载荷的
前驱是从扩张前的树算出的那一个。填充时右侧自动成立。 -/
theoremₛ It_extension_d.selection_l (succ : M.SuccessorOf α ξ) (ia : M.mem i α)
    (old : Itp_selected_parent_d ω α T O G R) (move : Rd_entry_d ξ p R') :
    Itp_selected_parent_d ω β T' O' G' R' ↔
      ∀ d L F, It_payload_d p d L F → Itp_parent_d ω T O G R ξ d i := by
  have xa := succ.predecessor_mem
  have keep := ext.prefix_l Z
  have ab := ext.1.predecessor_mem
  have pred := ext.new_pred_l Z tree ia
  have same d := keep.parent_iff_l Z tree next xa d i
  constructor
  · intro chosen d L F h
    exact (same d).mp (chosen _ ab _ i p d L F succ pred move h)
  intro choose j jb r u q d L F jr uj rq pay
  rcases (ext.1 j).mp jb with ja | eq
  · exact keep.chosen_l Z tree next old ja jr uj rq pay
  · have eq' := Z.1.eq_of_same_members _ _ eq
    subst j
    have rx := Structure.SuccessorOf.predecessor_eq Z.1 (tree.diagram.order.ordinal.mem jr.predecessor_mem) jr succ
    subst r
    obtain rfl := next.move_function.2 _ _ _ move rq
    obtain rfl := pred.unique_l Z next.diagram.order uj ab
    exact (same d).mpr (choose _ _ _ pay)

theoremₛ It_extension_d.membership_l (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (ab : Rd_entry_d α b O') (mb : It_mem_d I b) :
    ∀ u e, Rd_entry_d u e O' → It_mem_d I e := by
  intro u e ue
  have ub := (next.diagram.model_domain _).mpr ⟨_,ue⟩
  rcases (ext.1 u).mp ub with ua | eq
  · haveₛ⟨d,ud⟩ := (tree.diagram.model_domain u).mp ua
    exact next.diagram.model_function.2 _ _ _ (ext.2.2.1 _ _ ud) ue ▸ models _ _ ud
  · have eq' := Z.1.eq_of_same_members _ _ eq
    subst u
    exact next.diagram.model_function.2 _ _ _ ab ue ▸ mb

end YesMetaZFC.SetTheory.LargeCardinal
