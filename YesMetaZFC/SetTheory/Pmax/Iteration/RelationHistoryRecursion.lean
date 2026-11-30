import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAssemble
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 固定原迭代的任意序数长度提升 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 在同一个对象背景中选择所有阶段。后继使用输入的原滤子，极限使用输入的原腿。
    每个选出的实际记录保留两行和数学证书，全长递归同时保留各阶段的全部交换方程。 -/
theorem il_history_lift_l
    {ω γ T Q G V z d D S c N R m κ J P : M.Domain}
    (hw : M.IsOmega ω) (fixed : It_diagram_d I ω γ T Q G)
    (linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (zd : Rd_entry_d z d Q)
    (successors : Il_input_successors_d Z ω γ Q G z κ J V)
    (limits : Il_input_limits_d Z γ Q G)
    (sub : Ssub_d I c d N R D S) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (thD : Sc_theory_d I ω D S) (thN : Sc_theory_d I ω N R)
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ)
    (bd : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨m,hm⟩ ⟨P,pN⟩)
    (id : Id_ideal_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨J,sub.subset J jD⟩) :
    ∃ H Q' G' A F, M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H γ ∧
      Il_lifted_d Z ω z κ J V c m D (fun j : Fin 8 => [γ,T,Q,G,Q',G',A,F].get j) := by
  let op := Il_lift_next_d Z ω γ T Q G V z κ J c m D
  let ρ : Env M 12 := ⟨fun j => [ω,γ,T,Q,G,V,z,κ,J,c,m,D].get j,fun _ => z⟩
  let φ : BinarySchema 12 := {
    code := closedₛ il_lift_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest }
  have syntax_eq : φ.denote ρ = op := by
    funext H r
    apply propext
    exact readₛ il_lift_next_sat_l Z (ZF.modelsKP Z) ((ρ.push H).push r) ..
  have zγ := (fixed.model_domain z).mpr ⟨d,zd⟩
  have kN := sub.subset κ kD
  have jN := sub.subset J jD
  have step i H (hi : M.mem i γ) (seq : M.IsRecursiveSequence I op H i) : ∃ r, op H r := by
    have oi := seq.1.1
    rcases oi.classify Z.1 with empty | ⟨ξ,oξ,hs⟩ | lim
    · have e := Z.1.eq_of_same_members i z fun x => iff_of_false (empty x) (hz x)
      subst i
      obtain ⟨H',r,v,code,len,zr,pre,_,nc,mc,f,zf,identity⟩ :=
        il_input_root_l Z hw fixed hz zγ zd sub hm cut
      have inc : M.MemberSubset H H' := by
        intro p hp
        obtain ⟨x,y,xy⟩ := seq.1.2.1.1 p hp
        exact (hz x ((seq.1.2.2 x).mpr ⟨y,p,xy,hp⟩)).elim
      exact ⟨r,il_lift_write_l Z hi seq.1 pre len code zr inc (fun _ => ⟨nc,mc,f,zf,identity⟩)
        (fun k h => (hz k h.predecessor_mem).elim) (fun h => h.2.1.elim (fun x hx => (hz x hx).elim))⟩
    · have pre := il_lift_prefix_l Z fixed (fixed.order.ordinal.transitive i hi) seq
      have zi := oi.empty_mem_of_nonempty (ZF.modelsKP Z) ⟨ξ,hs.predecessor_mem⟩ hz
      obtain ⟨s,zs⟩ := (seq.1.2.2 z).mp zi
      obtain ⟨_,_,u,⟨code,len,_,_,models,_⟩,_,root,_,_⟩ := il_lift_read_l Z seq zs
      obtain ⟨zc,zm,f,zf,identity⟩ := root rfl
      have zsmall := (models z d).mpr ⟨len.predecessor_mem,zd⟩
      have kf := (identity κ κ).mpr ⟨kD,rfl⟩
      have jf := (identity J J).mpr ⟨jD,rfl⟩
      obtain ⟨H',r,v,code',len',pre',entries,F,a,j,n,X,W,q,ζ,J',f',L,b,C,U,l,
        iF,ia,j₀,xn,mx,zq,kq,jq,xf,trace,ib,xl,archive⟩ :=
        il_history_lift_successor_l Z hw hs hi fixed linear successors pre zs code zsmall zc zm zf
          sub.target sub.source kf jf kN hm pN jN kpD kpN thD thN uD uN bd id
      have inc := il_table_subset_l Z seq.1.2.1.1 (fun i a h => (entries i a).mpr (.inl h))
      have new i' (h : M.SuccessorOf i i') : i' = ξ := by
        rcases (hs i').mp h.predecessor_mem with lt | e
        · rcases (h ξ).mp hs.predecessor_mem with gt | e
          · exact (oi.wellOrder.linear.irrefl ξ hs.predecessor_mem
              (oi.wellOrder.linear.trans ξ hs.predecessor_mem i' h.predecessor_mem ξ hs.predecessor_mem gt lt)).elim
          · exact (Z.1.eq_of_same_members ξ i' e).symm
        · exact Z.1.eq_of_same_members i' ξ e
      refine ⟨r,il_lift_write_l Z hi seq.1 pre' len' code' ((entries i r).mpr (.inr ⟨rfl,rfl⟩)) inc
        (fun e => (hz ξ (e ▸ hs.predecessor_mem)).elim) ?_ (fun h => (it_successor_not_limit_l Z.1 oξ hs h).elim)⟩
      intro k hk
      have e := new k hk
      subst k
      exact ⟨F,n,X,W,q,ζ,J',f',L,b,C,U,l,iF,xn,mx,zq,kq,jq,xf,trace,ib,xl,archive⟩
    · have pre := il_lift_prefix_l Z fixed (fixed.order.ordinal.transitive i hi) seq
      obtain ⟨H',r,v,code,len,pre',entries,d',Y,W,row,model,cover⟩ :=
        il_input_append_limit_l Z hw fixed linear limits hi lim pre
      have inc := il_table_subset_l Z seq.1.2.1.1 (fun i a h => (entries i a).mpr (.inl h))
      exact ⟨r,il_lift_write_l Z hi seq.1 pre' len code ((entries i r).mpr (.inr ⟨rfl,rfl⟩)) inc
        (fun e => lim.2.1.elim fun x hx => (hz x (e ▸ hx)).elim)
        (fun k h => (it_successor_not_limit_l Z.1 (oi.mem h.predecessor_mem) h lim).elim)
        (fun _ => ⟨d',Y,W,row,model,fun y hy => by
          obtain ⟨k,g,x,hk,kg,xy⟩ := cover y hy
          exact ⟨k,hk,g,x,kg,xy⟩⟩)⟩
  obtain ⟨H,h⟩ := ZFC.transfinite_dependent_choice_l I CM hw fixed.order.ordinal φ ρ
    (fun i s hi hs => by
      rw [syntax_eq] at hs ⊢
      exact step i s hi hs)
  rw [syntax_eq] at h
  obtain ⟨Q',G',A,F,cert⟩ := il_lift_assemble_l Z fixed zγ h
  exact ⟨H,Q',G',A,F,h,cert⟩

end YesMetaZFC.SetTheory.Pmax
