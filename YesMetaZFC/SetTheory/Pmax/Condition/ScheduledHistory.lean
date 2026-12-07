import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledUnion
import YesMetaZFC.SetTheory.Pmax.Condition.TerminalNS
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 普通可迭代条件的全长 Ulam 调度迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每个递归值是截止到该阶段的完整实际前缀，与此前的每个值逐表相容。 -/
set_predicate Co_next_d / co_next_m (ω Ω z c κ J S F r) in M using Z, I, Z.1 :=
  ⟪∃ i, esp_domain(i,F) ∧ ∃ v : 6, rt_tuple_sat_l(v,r) ∧ KP.succ0_sat_l(v[0] ,i) ∧
    Co_history_d(ω,Ω,z,c,κ,J,S,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5]) ∧
    ∀ j s, rd_entry0_sat_l(j,s,F) → ∀ w : 6, rt_tuple_sat_l(w,s) →
      Co_keeps_d(w[0] ,w[2] ,w[3] ,w[4] ,w[5] ,v[2] ,v[3] ,v[4] ,v[5])⟫

theorem co_next_read_l {ω Ω z c κ J S F α i r : M.Domain}
    (run : M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F α) (ir : Rd_entry_d i r F) :
    ∃ H, M.IsRestrictionOf I H F i ∧ ∃ v : Fin 6 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) i ∧
      Co_history_d Z ω Ω z c κ J S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      ∀ j s, Rd_entry_d j s H → ∀ w : Fin 6 → M.Domain, Rt_tuple_d w s →
        Co_keeps_d (w 0) (w 2) (w 3) (w 4) (w 5) (v 2) (v 3) (v 4) (v 5) := by
  have iα := (run.1.2.2 i).mpr ⟨r,ir⟩
  obtain_dep ⟨H,cut,k,dom,v,code,hs,hist,old⟩ := run.2 i iα r ir
  have eq := Z.1.eq_of_same_members k i fun j => (dom j).trans ((run.1.restriction iα cut).2.2 j).symm
  subst k
  exact_pack ⟨H,cut,v,code,hs,hist,old⟩

theorem co_sequence_of_next_l {ω Ω z c κ J S F α : M.Domain}
    (run : M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F α) :
    Co_sequence_d Z ω Ω z c κ J S F α := by
  refine ⟨run.1,?_,?_⟩
  · intro i r ir
    obtain_dep ⟨_,_,v,code,hs,hist,_⟩ := co_next_read_l Z run ir
    exact ⟨v,code,hs,hist⟩
  · intro i j r s v w ij ir js cv cw
    obtain_dep ⟨H,cut,u,cu,_,_,old⟩ := co_next_read_l Z run js
    exact rt_tuple_inj_l cu cw ▸ old i r ((cut.2 i r).mpr ⟨ij,ir⟩) v cv

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 原递归允许在当步记录附加的一阶性质，前缀并与原四张表共用。 -/
theorem co_scheduled_history_schema_l {ω Ω z c X R κ J P S : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (limΩ : M.IsLimitOrdinal Ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (φ : BinarySchema n) (ρ : Env M n) (extra : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ F r, φ.denote ρ F r ↔ Co_next_d Z ω Ω z c κ J S F r ∧
      ∀ i, M.IsDomainOf I i F → ∀ v : Fin 6 → M.Domain, Rt_tuple_d v r → extra i (v 3) (v 4))
    (emptyExtra : ∀ G H, extra z G H)
    (advance : ∀ i T Q G H E, (i = Ω ∨ M.mem i Ω) → Co_history_d Z ω Ω z c κ J S i T Q G H E →
      ∃ β T' Q' G' H' E', M.SuccessorOf β i ∧ Co_history_d Z ω Ω z c κ J S β T' Q' G' H' E' ∧
        Co_keeps_d i Q G H E Q' G' H' E' ∧ extra i G' H') :
    ∃ γ F T Q G H E, M.SuccessorOf γ Ω ∧ M.IsRecursiveSequence I (φ.denote ρ) F γ ∧
      Co_history_d Z ω Ω z c κ J S γ T Q G H E ∧
      ∃ r, Rd_entry_d Ω r F ∧ Rt_tuple_d (fun i : Fin 6 => [γ,T,Q,G,H,E].get i) r := by
  obtain_dep ⟨γ,oγ,hγ⟩ := KP.ordinal_successor_l kp limΩ.1
  let op := φ.denote ρ
  have plain {F i : M.Domain} (run : M.IsRecursiveSequence I op F i) :
      M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F i := by
    refine ⟨run.1,fun j hj r jr => ?_⟩
    obtain_dep ⟨A,cut,hr⟩ := run.2 j hj r jr
    exact ⟨A,cut,((read A r).mp hr).1⟩
  have write {i F β T Q G H E : M.Domain} (dom : M.IsDomainOf I i F) (hβ : M.SuccessorOf β i)
      (hist : Co_history_d Z ω Ω z c κ J S β T Q G H E)
      (old : ∀ j s, Rd_entry_d j s F → ∀ v : Fin 6 → M.Domain, Rt_tuple_d v s →
        Co_keeps_d (v 0) (v 2) (v 3) (v 4) (v 5) Q G H E) (tip : extra i G H) : ∃ r, op F r := by
    let v : Fin 6 → M.Domain := fun i => [β,T,Q,G,H,E].get i
    obtain_dep ⟨r,code⟩ := rt_tuple_exists_l kp v
    refine ⟨r,(read F r).mpr ⟨⟨i,dom,v,code,hβ,hist,old⟩,?_⟩⟩
    intro j dj w cw
    have e := Z.1.eq_of_same_members i j (fun a => (dom a).trans (dj a).symm)
    exact rt_tuple_inj_l code cw ▸ e ▸ tip
  have step i F (iγ : M.mem i γ) (run : M.IsRecursiveSequence I op F i) : ∃ r, op F r := by
    have iΩ : i = Ω ∨ M.mem i Ω := ((hγ i).mp iγ).elim Or.inr (fun e => .inl (Z.1.eq_of_same_members i Ω e))
    have oi := run.1.1
    have seq := co_sequence_of_next_l Z (plain run)
    rcases oi.classify Z.1 with empty | ⟨ξ,_,hs⟩ | lim
    · have iz := Z.1.eq_of_same_members i z fun x => iff_of_false (empty x) (zero x)
      subst i
      have zΩ := limΩ.1.empty_mem_of_nonempty kp limΩ.2.1 zero
      obtain_dep ⟨β,T,Q,G,H,E,hβ,hist⟩ := co_scheduled_root_l Z hw zero zΩ root count
      exact write run.1.2.2 hβ hist (fun j s js _ _ => (zero j ((run.1.2.2 j).mpr ⟨s,js⟩)).elim) (emptyExtra G H)
    · obtain ⟨r,ξr⟩ := (run.1.2.2 ξ).mp hs.predecessor_mem
      obtain_dep ⟨v,cv,len,hist⟩ := seq.row ξ r ξr
      have vi := Z.1.eq_of_same_members (v 0) i fun x => (len x).trans (hs x).symm
      obtain_dep ⟨β,T,Q,G,H,E,hβ,new,keep,tip⟩ := advance i _ _ _ _ _ iΩ
        (show Co_history_d Z ω Ω z c κ J S i (v 1) (v 2) (v 3) (v 4) (v 5) from vi ▸ hist)
      refine write run.1.2.2 hβ new ?_ tip
      intro j s js w cw
      have ji := (run.1.2.2 j).mpr ⟨s,js⟩
      rcases (hs j).mp ji with jξ | eq
      · exact (seq.keep j ξ s r w v jξ js ξr cw cv).trans_l
          (co_successor_prefix_l Z.1 oi ji (seq.read_l Z js cw).1) keep
      · have eq := Z.1.eq_of_same_members j ξ eq
        subst j
        have sr := run.1.2.1.2 ξ s r js ξr
        subst s
        have eq := rt_tuple_inj_l cw cv
        subst w
        exact vi.symm ▸ keep
    · obtain_dep ⟨T,Q,G,H,E,hist,old⟩ := co_sequence_union_l Z lim seq
      obtain_dep ⟨β,T',Q',G',H',E',hβ,new,keep,tip⟩ := advance i _ _ _ _ _ iΩ hist
      exact write run.1.2.2 hβ new (fun j s js v cv => (old j s v js cv).trans_l
        (co_successor_prefix_l Z.1 oi ((run.1.2.2 j).mpr ⟨s,js⟩) (seq.read_l Z js cv).1) keep) tip
  obtain_dep ⟨F,run⟩ := ZFC.transfinite_dependent_choice_l I CM hw oγ φ ρ step
  obtain ⟨r,Ωr⟩ := (run.1.2.2 Ω).mp hγ.predecessor_mem
  obtain_dep ⟨_,_,v,code,len,cert,_⟩ := co_next_read_l Z (plain run) Ωr
  have vg := Z.1.eq_of_same_members (v 0) γ fun x => (len x).trans (hγ x).symm
  have eq : v = (fun i : Fin 6 => [γ,v 1,v 2,v 3,v 4,v 5].get i) :=
    funext (Fin.cases vg (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))
  exact_pack ⟨γ,F,v 1,v 2,v 3,v 4,v 5,hγ,run,vg ▸ cert,r,Ωr,eq ▸ code⟩

/-- 在同一个背景内递归，收集从根到 ω₁ 末行的全部实际模型、原箭头和滤子。 -/
theorem co_scheduled_history_l {ω Ω z c X R κ J P S : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (limΩ : M.IsLimitOrdinal Ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (iterable : Co_iterable_d Z ω Ω z c κ J)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D) :
    ∃ γ F T Q G H E, M.SuccessorOf γ Ω ∧ M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F γ ∧
      Co_history_d Z ω Ω z c κ J S γ T Q G H E ∧
      ∃ r, Rd_entry_d Ω r F ∧ Rt_tuple_d (fun i : Fin 6 => [γ,T,Q,G,H,E].get i) r := by
  let ρ : Env M 7 := ⟨fun i => [ω,Ω,z,c,κ,J,S].get i,fun _ => z⟩
  let φ : BinarySchema 7 := {
    code := closedₛ co_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest }
  have read F r : φ.denote ρ F r ↔ Co_next_d Z ω Ω z c κ J S F r := readₛ co_next_sat_l Z kp ((ρ.push F).push r) ..
  obtain_dep ⟨γ,F,T,Q,G,H,E,hγ,run,hist,last⟩ := co_scheduled_history_schema_l CM hw limΩ zero root count φ ρ
    (fun _ _ _ => True) (fun F r => (read F r).trans ⟨fun h => ⟨h,fun _ _ _ _ => True.intro⟩,And.left⟩)
    (fun _ _ => True.intro) (by
      intro i T Q G H E iΩ hist
      obtain_dep ⟨β,T',Q',G',H',E',hβ,new,keep⟩ := co_scheduled_advance_l CM hw (ZFC.dc_l I CM hw) limΩ hΩ
        iΩ zero iterable root disjoint hist
      exact_pack ⟨β,T',Q',G',H',E',hβ,new,keep,True.intro⟩)
  have eq : φ.denote ρ = Co_next_d Z ω Ω z c κ J S := funext fun F => funext fun r => propext (read F r)
  exact_pack ⟨γ,F,T,Q,G,H,E,hγ,eq ▸ run,hist,last⟩

/-- 从可数根和普通可迭代性实际构造 NS 正确的 ω₁ 长历史，同时返回同一份末模型和末映射。 -/
theorem co_condition_align_ns_l {ω Ω z c X R κ J P NS : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω NS)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (iterable : Co_iterable_d Z ω Ω z c κ J) :
    ∃ S γ F T Q G H E d Y W r J' C, M.SuccessorOf γ Ω ∧
      M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F γ ∧ Co_history_d Z ω Ω z c κ J S γ T Q G H E ∧
      (∃ L B, M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf B Ω ∧ Fn0_d L B S) ∧
      (∃ s, Rd_entry_d Ω s F ∧ Rt_tuple_d (fun i : Fin 6 => [γ,T,Q,G,H,E].get i) s) ∧
      Rd_entry_d Ω d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y W ∧ It_map_d G z Ω r ∧ Rd_entry_d κ Ω r ∧
      Rd_entry_d J J' r ∧ Oc_club_d Ω C ∧ ∀ B, M.mem B J' ↔ M.mem B Y ∧ M.mem B NS := by
  obtain_dep ⟨e,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨e,id.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,id.1⟩ hΩ
  obtain_dep ⟨L,B,S,prod,power,sf,stationary,disjoint⟩ := co_ulam_schedule_l CM hw wΩ hΩ ns
  obtain_dep ⟨γ,F,T,Q,G,H,E,hγ,run,hist,last⟩ := co_scheduled_history_l CM hw hΩ reg.isLimitOrdinal zero root count iterable disjoint
  have data := hist
  obtain_dep ⟨diag,linear,zc,stages,_,_,_,steps,limits,schedule⟩ := data
  have read i c X R (iΩ : M.mem i Ω) (ic : Rd_entry_d i c Q) (src : Smem_d I c X R) :=
    co_enum_read_l Z ((co_stage_read_l Z diag stages ((diag.model_domain i).mpr ⟨c,ic⟩) ic src).2 iΩ)
  have stage i (iγ : M.mem i γ) : ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R := by
    obtain_dep ⟨c,X,R,ic,tr,src,_⟩ := stages i iγ
    exact_pack ⟨c,X,R,ic,tr,src⟩
  obtain_dep ⟨d,Y,W,r,J',C,Ωd,tr,endRow,zr,kΩ,jJ,club,trace⟩ :=
    co_history_terminal_ns_l Z hw wΩ hΩ reg hγ.predecessor_mem ns diag linear zero zc root.model root.transitive
      root.kappa_mem root.limit.1 root.ideal_mem root.ideal stage (fun i c X R hi ic src => (read i c X R hi ic src).1)
      (fun i c X R hi ic src => (read i c X R hi ic src).2) steps limits schedule prod (fn0_function_l kp sf).2.1 stationary
  exact_pack ⟨S,γ,F,T,Q,G,H,E,d,Y,W,r,J',C,hγ,run,hist,⟨L,B,prod,power,sf⟩,last,Ωd,tr,endRow,zr,kΩ,jJ,club,trace⟩

end YesMetaZFC.SetTheory.Pmax
