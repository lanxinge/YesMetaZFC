import YesMetaZFC.SetTheory.Pmax.Closure.GenericTerminalRank
import YesMetaZFC.SetTheory.Pmax.Closure.DescendingHistory
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport
import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrder
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 实际泛型中的参数集合与末腿的参数迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe v s
variable {N : Structure.{v}} {E : Structure.{s}} (W : N.Models ZF) (Z : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Co_generic_arg_d / co_generic_arg_m (q a) in E using Z.1 :=
  ⟪∃ D, ∃ J, rt_tuple0_sat_l(rowₛ[D,J,a] ,q)⟫

/-- 从真实泛型集合按原三元组取第三坐标，再在扩张内部取并。 -/
theorem co_generic_parameter_union_l (Z : E.Models ZF)
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω Ω z B R : N.Domain} (ord : Co_pmax_poset_d W ω Ω z B R)
    {G : N.Domain → Prop} (generic : Generic_d N B R B G)
    {X : E.Domain} (hX : ∀ x, E.mem x X ↔ ∃ q, G q ∧ j q = x) :
    ∃ A, ∀ x, E.mem x A ↔ ∃ q, G q ∧ ∃ Q : Co_pmax_condition_d W ω Ω z q, E.mem x (j Q.a.val) := by
  obtain_dep ⟨b,_⟩ := KP.exists_empty (ZF.modelsKP Z)
  let ρ : Env E 0 := ⟨Fin.elim0,fun _ => b⟩
  let φ : BinarySchema 0 := {code := closedₛ co_generic_arg_m (.bound 1) .newest}
  have sat q a : φ.denote ρ q a ↔ Co_generic_arg_d q a :=
    readₛ co_generic_arg_sat_l Z ((ρ.push q).push a) ..
  have code {q} (Q : Co_pmax_condition_d W ω Ω z q) : φ.denote ρ (j q) (j Q.a.val) := by
    have tag := (cl_tuple_image_l Z.1 W.1 j ji jf).mp Q.code
    have eq : (fun i : Fin 3 => j ([Q.D,Q.J.val,Q.a.val].get i)) =
        (fun i : Fin 3 => Surface.sp_cons (j Q.D) (Surface.sp_cons (j Q.J.val)
          (Surface.sp_cons (j Q.a.val) Fin.elim0)) i) := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun d => Fin.elim0 d) k) j) i <;> rfl
    exact (sat _ _).mpr ⟨j Q.D,j Q.J.val,eq ▸ tag⟩
  have unique q a b (ha : φ.denote ρ q a) (hb : φ.denote ρ q b) : a = b := by
    obtain_dep ⟨D,J,tag⟩ := (sat q a).mp ha
    obtain_dep ⟨U,K,tag'⟩ := (sat q b).mp hb
    exact congrFun (rt_tuple_inj_l tag tag') (2 : Fin 3)
  obtain ⟨U,vals⟩ := ZF.exists_functionalImage Z φ ρ X (fun q hq => by
    obtain ⟨q,gq,rfl⟩ := (hX q).mp hq
    obtain ⟨Q⟩ := (ord.carrier q).mp (generic.proper q gq).1
    exact ⟨j Q.a.val,code Q⟩) unique
  obtain_dep ⟨A,un⟩ := KP.exists_union (ZF.modelsKP Z) U
  refine ⟨A,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨a,ha,xa⟩ := (un x).mp hx
    obtain_dep ⟨q,hq,qa⟩ := (vals a).mp ha
    obtain ⟨q,gq,rfl⟩ := (hX q).mp hq
    obtain ⟨Q⟩ := (ord.carrier q).mp (generic.proper q gq).1
    exact ⟨q,gq,Q,unique _ _ _ qa (code Q) ▸ xa⟩
  · rintro ⟨q,gq,Q,xa⟩
    exact (un x).mpr ⟨_,(vals _).mpr ⟨j q,(hX _).mpr ⟨q,gq,rfl⟩,code Q⟩,xa⟩

/-- 末参数是 Ω 的子集，其在每个早期临界点像以下的迹就是该行的参数。 -/
theorem Co_generic_terminal_d.parameter_trace_l
    {ω Ω z c κ J T Q F H u X R a Y : E.Domain} (hw : E.IsOmega ω)
    (src : Smem_d I c X R) (tr : E.TransitiveSet X) (aX : E.mem a X) (ak : E.MemberSubset a κ)
    (hist : Co_trans_history_d Z ω z c κ J Ω T Q F H)
    (terminal : Co_generic_terminal_d Z ω Ω z c κ J Q F H u Y) :
    ∃ b, Rd_entry_d a b u ∧ E.MemberSubset b Ω ∧
      ∀ i f k a', It_map_d F z i f → Rd_entry_d κ k f → Rd_entry_d a a' f →
        ∀ x, E.mem x k → (E.mem x b ↔ E.mem x a') := by
  obtain_dep ⟨_,_,_,_,d,S,P,_,_,_,tY,dst,cone,_,zu,ku,_,_,hold⟩ := terminal
  have root := cone.elementary z u c X R zu hist.first src.1
  obtain_dep ⟨b,_,ab⟩ := root.1.1.2.2 a aX
  refine ⟨b,ab,(Smap_d.subset_l Z hw tr tY src dst root ab ku).mp ak,?_⟩
  intro i f k a' zf kf af x xk
  have iΩ := (hist.diagram.order.bound z i (hist.diagram.map_bound_l Z zf)).2
  obtain_dep ⟨g,ig⟩ := (cone.domain i).mp iΩ
  obtain_dep ⟨d',Y',S',di,_,si⟩ := hist.rows i iΩ
  have tail := cone.elementary i g d' Y' S' ig di si.1
  have head := hist.diagram.elementary z i f c X R d' Y' S' zf hist.first di src.1 si.1
  obtain_dep ⟨b',_,a'b⟩ := tail.1.1.2.2 a' (head.1.1.output_mem_of_pairMember af)
  have same := root.1.1.1.2 a b' b (cone.commute z i f u g zf zu ig a a' b' af a'b) ab
  exact (Smap_d.member_l I Z hw si dst tail (hold i f k x g zf kf xk ig) (same ▸ a'b)).symm

end YesMetaZFC.SetTheory.Pmax
