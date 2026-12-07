import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryGroundImage

/-! # 实际原前缀在成员满扩张中的运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L
variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
include ei ef

/-- 旧传递史的原行、实际后继、极限覆盖及滤子索引同时进入真实扩张。 -/
theorem co_trans_history_image_l {ω z c κ U D S α T Q G H : N.Domain}
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (src : Smem_d J c D S) (ext : Extensional (smdl_structure_l J (R := S) src.1.2.1))
    (hist : Co_trans_history_d W ω z c κ U α T Q G H) :
    Co_trans_history_d Z (e ω) (e z) (e c) (e κ) (e U) (e α) (e T) (e Q) (e G) (e H) := by
  obtain_dep ⟨diag,lin,steps,limits⟩ :=
    il_iteration_image_l W Z e ei ef hw hw' hist.diagram hist.linear hist.first src.1 ext hist.steps hist.limits
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  refine_pack ⟨diag,lin,(entry z c Q).mp hist.first,?_,steps,limits,?_⟩
  · intro i iα
    obtain ⟨j,ja,rfl⟩ := (ef α i).mp iα
    obtain_dep ⟨d,X,R,jd,tr,m⟩ := hist.rows j ja
    exact_pack ⟨e d,e X,e R,(entry j d Q).mp jd,image_transitive_l e ef tr,image_smem_l e ei ef L K m⟩
  · intro i u iu
    obtain_dep ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e ef hist.steps.1.1 i u).mp iu
    obtain_dep ⟨ja,p,s⟩ := hist.filter_index j v jv
    exact ⟨mem.mpr ja,e p,image_successor_l (hEN := Z.1) e ei ef W.1 s⟩

include W Z in
/-- 指定旧腿随完整图运输，反向同样保留精确见证。 -/
theorem co_history_leg_iff_l {G i j f : N.Domain} :
    It_map_d G i j f ↔ It_map_d (e G) (e i) (e j) (e f) := by
  let ρ : Env N 4 := ⟨fun k => [G,i,j,f].get k,fun _ => G⟩
  exact it_map0_iff_l.symm.trans
    ((it_map0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l e ei ef (it_map0_delta_l ..) ρ).trans
        ((it_map0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans
          it_map0_iff_l)))

include Z in
/-- 阶段相容性经原图的逐点包含双向保持，包括入腿的全部定义域。 -/
theorem co_history_stage_image_l {ω z c κ U α T Q G H β S Q' G' H' i : N.Domain}
    (A : Co_trans_history_d W ω z c κ U α T Q G H)
    (B : Co_trans_history_d W ω z c κ U β S Q' G' H') :
    Co_history_stage_same_d i Q Q' G G' H H' ↔
      Co_history_stage_same_d (e i) (e Q) (e Q') (e G) (e G') (e H) (e H') := by
  have entry := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have val {F : N.Domain} (rel : N.IsSetRelation J F) {x : M.Domain} (a : Rd_entry_d (e i) x (e F)) :
      ∃ y, e y = x := by
    obtain_dep ⟨_,b,_,_,eq⟩ := (image_entries_l e ef rel (e i) x).mp a
    exact ⟨b,eq⟩
  have arrow {F : N.Domain} (rel : N.IsSetRelation J F) {k f : M.Domain} (a : It_map_d (e F) k (e i) f) :
      ∃ g, e g = f := by
    obtain_dep ⟨r,_,rf⟩ := a
    obtain_dep ⟨s,g,_,_,eq⟩ := (image_entries_l e ef rel r f).mp rf
    exact ⟨g,eq⟩
  have earlier k (h : k = e i ∨ M.mem k (e i)) : ∃ j, (j = i ∨ N.mem j i) ∧ e j = k := by
    rcases h with rfl | h
    · exact ⟨i,.inl rfl,rfl⟩
    · obtain_dep ⟨j,ji,eq⟩ := (ef i k).mp h
      exact ⟨j,.inr ji,eq⟩
  have moveLeg {F k f : N.Domain} : It_map_d F k i f ↔ It_map_d (e F) (e k) (e i) (e f) :=
    co_history_leg_iff_l W Z e ei ef
  constructor
  · intro h
    refine ⟨fun x => ⟨?_,?_⟩,fun k ki f => ?_,fun x => ⟨?_,?_⟩⟩
    · intro ix
      obtain ⟨y,rfl⟩ := val A.diagram.model_function.1 ix
      exact (entry i y Q').mp ((h.model y).mp ((entry i y Q).mpr ix))
    · intro ix
      obtain ⟨y,rfl⟩ := val B.diagram.model_function.1 ix
      exact (entry i y Q).mp ((h.model y).mpr ((entry i y Q').mpr ix))
    · obtain ⟨j,ji,rfl⟩ := earlier k ki
      constructor
      · intro jf
        obtain ⟨g,rfl⟩ := arrow A.diagram.map_function.1 jf
        exact moveLeg.mp ((h.arrows j ji g).mp (moveLeg.mpr jf))
      · intro jf
        obtain ⟨g,rfl⟩ := arrow B.diagram.map_function.1 jf
        exact moveLeg.mp ((h.arrows j ji g).mpr (moveLeg.mpr jf))
    · intro ix
      obtain ⟨y,rfl⟩ := val A.steps.1.1 ix
      exact (entry i y H').mp ((h.filter y).mp ((entry i y H).mpr ix))
    · intro ix
      obtain ⟨y,rfl⟩ := val B.steps.1.1 ix
      exact (entry i y H).mp ((h.filter y).mpr ((entry i y H').mpr ix))
  · intro h
    exact ⟨fun x => (entry i x Q).trans ((h.model (e x)).trans (entry i x Q').symm),
      fun j ji f => moveLeg.trans
        ((h.arrows (e j) (ji.imp (congrArg e) mem.mpr) (e f)).trans moveLeg.symm),
      fun x => (entry i x H).trans ((h.filter (e x)).trans (entry i x H').symm)⟩

end YesMetaZFC.SetTheory.Pmax
