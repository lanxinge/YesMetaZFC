import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureReading

/-! # 纯理论逐行计算内部公式

第 n 行理论同时处理每个行号不超过 n 的子程序。对子程序的解释允许任意
层内有限赋值和任意包含待查行的序数界。存在量词改变赋值，或非可以缩小查询界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable {E : M.Domain}
variable (l : M.Models KP) in
set_predicate Rth_correct_d / rth_correct_m (X R θ E F m t n D) in M using l.1,(kp_pair_l l) :=
  ⟪∀ r ∈ m, r ⊆ n → ∀ s ∈ E, ∀ p ∈ X, Rth_arg_d(p,F,s,t) →
    ∀ a ∈ θ, r ∈ a → ∀ Q, Rth_at_d(D,a,p,Q) →
      (rd_entry0_sat_l(r,t,Q) ↔ Ssat_d(X,R,E,F,m,r,s))⟫

variable (l : M.Models KP) in
set_predicate Rth_above_d / rth_above_m (ω c X θ κ n) in M using l,l.1 :=
  ⟪∀ i ∈ n, ∀ D r, Rth_level_d(ω,c,X,θ,i,D,r) → κ ∈ r⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (form : Sfm_d I ω m F) (bound : Sbound_d I F δ)
  (space : M.IsFunctionSpace I E δ X) (ev : Seval_d I X R E F m H)
  (row : Rd_entry_d r w F) (se : M.mem s E)
include form ev row se space in
theoremₛ Rth_atom_d.true_l (h : Rth_atom_d k R s w) : Ssat_d I X R E F m r s := by
  obtain_dep ⟨i,j,x,y,ix,jy,yes⟩ := h
  rcases yes with ⟨op,xy⟩ | ⟨op,eq⟩
  · exact (ssat_rel_l I Z form ev row op space se ix jy).mpr xy
  · exact (ssat_eq_l I Z form ev row op space se ix jy).mpr eq

include form bound ev row se space in
theoremₛ rth_true_atom_l
    (atom : (∃ i j, Sop_d I 0 w i j) ∨ ∃ i j, Sop_d I 1 w i j)
    (h : Ssat_d I X R E F m r s) : Rth_atom_d k R s w := by
  have fn := (space s).mp se
  rcases atom with ⟨i,j,op⟩ | ⟨i,j,op⟩ <;>
    obtain ⟨ib,jb⟩ := bound.operands_l I row op <;>
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i ib <;>
    obtain_dep ⟨y,_,jy⟩ := fn.2.2 j jb
  · exact ⟨i,j,x,y,ix,jy,.inl ⟨op,(ssat_rel_l I Z form ev row op space se ix jy).mp h⟩⟩
  · exact ⟨i,j,x,y,ix,jy,.inr ⟨op,(ssat_eq_l I Z form ev row op space se ix jy).mp h⟩⟩

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
  (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (dw : M.mem δ ω)
  (query : Rth_query_d k ω c X t (Rth_eval_d k X R))
include form bound space ev ot tx tr query

theoremₛ rth_correct_zero_l (empty : ∀ i, ¬ M.mem i n) (base : Rth_base_d k ω c X θ D) :
    Rth_correct_d k X R θ E F m t n D := by
  intro r rm rn s se p px arg a at' ra Q tab
  obtain_dep ⟨w,row⟩ := (form.2.1.2.2 r).mp rm
  rw [rth_base_read_l tr arg form.2.1.2.1 row query (ot.mem at') (fun x h =>
    tx x (ot.transitive _ at' x h)) ra base tab]
  refine ⟨fun h => h.true_l Z form space ev row se,rth_true_atom_l Z form bound space ev row se ?_⟩
  rcases form.2.2 r w row with ⟨i,j,op,_⟩ | ⟨i,j,op,_⟩ | ⟨i,_,_,ir,_⟩ | ⟨_,j,_,_,jr⟩
  · exact .inl ⟨i,j,op⟩
  · exact .inr ⟨i,j,op⟩
  · exact (empty i (rn i ir)).elim
  · exact (empty j (rn j jr)).elim

include hw cl dw

theoremₛ rth_correct_next_l (on : M.IsOrdinal n) (add : M.SuccessorOf β n) (prev : Rth_project_d θ X D ρ)
    (wr : M.mem ω ρ) (next : Rth_next_d k ω c X θ D ρ G)
    (low : Rth_correct_d k X R θ E F m t n D) : Rth_correct_d k X R θ E F m t β G := by
  intro r rm rb s se p px arg a at' ra Q tab
  have fn := (space s).mp se
  have rt := prev.sub_l ot
  have wt := rt _ wr
  have rx : M.MemberSubset ρ X := fun x xr => tx x (rt x xr)
  have om := form.2.1.1
  have rw' := (hw.isOrdinal k).transitive m form.1 r rm
  obtain_dep ⟨w,row⟩ := (form.2.1.2.2 r).mp rm
  have node := form.2.2 r w row
  -- 上一级的断言同时允许改变赋值或缩小理论界。
  have child i (ir : M.mem i r) := by
    have sub : M.MemberSubset i n := by
      rcases (add i).mp (rb i ir) with h | h
      · exact on.transitive _ h
      · exact fun y yi => (h y).mp yi
    exact low i (om.transitive _ rm i ir) sub
  rw [rth_next_read_l tr arg form.2.1.2.1 row query (ot.mem at')
    (fun x h => tx x (ot.transitive _ at' x h)) ra cl rx prev wr next tab]
  constructor
  · rintro (atom | ⟨b,br,q,qx,T,_,hit,i,j,jb,body⟩)
    · exact atom.true_l Z form space ev row se
    have bt := rt b br
    rcases body with ⟨op,eq,ib,no⟩ | ⟨op,x,y,xx,yx,key,write,yes⟩
    · subst q
      obtain ⟨ir,jr⟩ := node.refs_l I k op
      rw [ssat_nor_l I Z form ev row op se]
      exact fun h => no (h.imp (child i ir s se p px arg b bt ib T hit).mpr
        (child j jr s se p px arg b bt jb T hit).mpr)
    · have jr := (node.refs_l I k op).2
      have up := (se_write_l k fn.1.1).mp write
      have ye := (space y).mpr (up.function_l I fn (bound.operands_l I row op).1 xx)
      exact (ssat_exists_l I Z form ev row op se).mpr
        ⟨x,y,xx,up,(child j jr y ye q qx key b bt jb T hit).mp yes⟩
  · intro h
    rcases node with ⟨i,j,op,_⟩ | ⟨i,j,op,_⟩ | ⟨i,j,op,ir,jr⟩ | ⟨i,j,op,_,jr⟩
    · exact .inl (rth_true_atom_l Z form bound space ev row se (.inl ⟨i,j,op⟩) h)
    · exact .inl (rth_true_atom_l Z form bound space ev row se (.inr ⟨i,j,op⟩) h)
    · have iw := (hw.isOrdinal k).transitive r rw' i ir
      have jw := (hw.isOrdinal k).transitive r rw' j jr
      obtain_dep ⟨T,tx',hit⟩ := prev.2 ω wr p px
      have no := (ssat_nor_l I Z form ev row op se).mp h
      exact .inr ⟨ω,wr,p,px,T,tx',hit,i,j,jw,.inl ⟨op,rfl,iw,fun yes =>
        no (yes.imp (child i ir s se p px arg ω wt iw T hit).mp (child j jr s se p px arg ω wt jw T hit).mp)⟩⟩
    · have jw := (hw.isOrdinal k).transitive r rw' j jr
      obtain_dep ⟨x,y,xx,up,yes⟩ := (ssat_exists_l I Z form ev row op se).mp h
      have yf := up.function_l I fn (bound.operands_l I row op).1 xx
      have yx := rd_finite_seq_mem_l Z hw cl xx dw yf
      obtain ⟨fx,_,kx⟩ := arg.mem_l tr px
      obtain_dep ⟨q,qx,key⟩ := rth_arg_l k cl fx yx kx
      obtain_dep ⟨T,tx',hit⟩ := prev.2 ω wr q qx
      exact .inr ⟨ω,wr,q,qx,T,tx',hit,i,j,jw,.inr ⟨op,x,y,xx,yx,key,(se_write_l k fn.1.1).mpr up,
        (child j jr y ((space y).mpr yf) q qx key ω wt jw T hit).mpr yes⟩⟩

omit ev in
/-- 在到达本级前，只要求每个严格较低级的 ω 理论仍能完整取得。 -/
theoremₛ Rth_level_d.correct_l (h : Rth_level_d k ω c X θ n D ρ)
    (large : Rth_above_d k ω c X θ ω n) : Rth_correct_d k X R θ E F m t n D := by
  obtain_dep ⟨H,ev⟩ := seval_exists_l I Z X R E F form.2.1.1
  apply hw.induction (fun i => ∀ G σ, Rth_level_d k ω c X θ i G σ →
    Rth_above_d k ω c X θ ω i → Rth_correct_d k X R θ E F m t i G)
    ?_ ?_ ?_ n h.unfold_l.1 D ρ h large
  · obtainₛ B,read := ⟪i ∈ ω | ∀ G r, Rth_level_d(ω,c,X,θ,i,G,r) → Rth_above_d(ω,c,X,θ,ω,i) →
      Rth_correct_d(X,R,θ,E,F,m,t,i,G)⟫ using I
    exact ⟨B,read⟩
  · intro e empty _ _ g _
    exact rth_correct_zero_l Z form bound space ev ot tx tr query empty (g.zero_l empty)
  · intro i iw ih j ij G σ g big
    obtain_dep ⟨A,τ,prev,next⟩ := g.prev_l hw ij
    have low := ih A τ prev (fun x xi => big x ((ij x).mpr (.inl xi)))
    exact rth_correct_next_l Z form bound space ev hw ot tx tr cl dw query
      (hw.members_areOrdinals k _ iw) ij prev.unfold_l.2.1 (big i ij.predecessor_mem _ _ prev) next low

end YesMetaZFC.SetTheory.InnerModel
