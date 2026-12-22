import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # 内部 Σ₁ 程序的存在前缀

从有界矩阵的根 q 向外，每经过一行存在指令，就把该槽号加入 D。
同一槽可以反复出现。记录 H 只列所用的行，核验沿原程序的行号下降。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω c X Y A B D E F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n l f g h : M.Domain}

variable (e : Extensional M) in
set_predicate Sbc_add_d / sbc_add_m (D E i) in M using e :=
  ⟪i ∈ D ∧ (∀ x ∈ E, x ∈ D) ∧ ∀ x ∈ D, x ∈ E ∨ Formula.satisfies_extensionalEq_iff_eq(x,i)⟫

variable (k : M.Models KP) in
set_predicate Sbc_path_d / sbc_path_m (U b m F q H) in M using k,k.1 :=
  ⟪∀ w ∈ H, ∃ r ∈ m, ∃ D ∈ U, kpair0_sat_l(w,r,D) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(r,q) ∧ num0_sat_l[0] (D)) ∨
      ∃ i ∈ b, ∃ j ∈ r, ∃ E ∈ U, Sb_at0_d[3] (U,F,r,i,j) ∧
        rd_entry0_sat_l(j,E,H) ∧ Sbc_add_d(D,E,i))⟫

theoremₛ sbc_add_delta_l {d} (D E i : Term d) : (sbc_add_m D E i).IsDelta0 :=
  .conj (.mem ..) (.conj (.forallMem _ (.mem ..)) (.forallMem _ (.disj (.mem ..) (.atom ..))))

theoremₛ sbc_path_delta_l {d} (U b m F q H : Term d) : (sbc_path_m U b m F q H).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj
    (.conj (.atom ..) (num0_delta_l ..)) (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (sb_at0_delta_l ..) (.conj (rd_entry0_delta_l ..) (sbc_add_delta_l ..))))))))))

theoremₛ Sbc_path_d.step_l {k : M.Models KP} (tr : M.TransitiveSet U) (fu : M.mem F U)
    (path : Sbc_path_d k U b m F q H) (row : Rd_entry_d r D H) :
    M.mem r m ∧ M.mem D U ∧ ((r = q ∧ Num_d 0 D) ∨
      ∃ i, M.mem i b ∧ ∃ j, M.mem j r ∧ ∃ E, M.mem E U ∧ Sb_at_d (kp_pair_l k) 3 F r i j ∧
        Rd_entry_d j E H ∧ Sbc_add_d D E i) := by
  obtain_dep ⟨w,code,wh⟩ := row
  obtain_dep ⟨_,rm,_,du,tag,check⟩ := path w wh
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code tag
  refine ⟨rm,du,check.imp_right ?_⟩
  rintro ⟨i,ib,j,jr,E,eu,at',edge,add⟩
  exact ⟨i,ib,j,jr,E,eu,(sb_at0_read_l tr fu).mp at',edge,add⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在包含程序的传递基本运算闭集中给出前缀的记录和覆盖槽集。 -/
theoremₛ sbc_path_l (tr : M.TransitiveSet U) (cl : Rd_closed_d U) (fu : M.mem F U)
    (form : Sfm_d I ω m F) (bound : Sbound_d I F b)
    (roots : Ss1_roots_d I F m T V) (rv : M.mem r V) :
    ∃ q, M.mem q T ∧ ∃ D H, M.mem D U ∧ M.mem H U ∧ Sbc_path_d k U b m F q H ∧ Rd_entry_d r D H := by
  have rm := roots.2.1 r rv
  have om := form.2.1.1
  apply (om.mem rm).inductionWithin (fun i => M.mem i V →
    ∃ q, M.mem q T ∧ ∃ D H, M.mem D U ∧ M.mem H U ∧ Sbc_path_d k U b m F q H ∧ Rd_entry_d i D H)
    ?_ ?_ rv
  · obtainₛ B,read := ⟪i ∈ r | ¬ (i ∈ V → ∃ q ∈ T, ∃ D H, D ∈ U ∧ H ∈ U ∧
      Sbc_path_d(U,b,m,F,q,H) ∧ rd_entry0_sat_l(i,D,H))⟫
    exact ⟨B,read⟩
  intro a _ _ ih av
  have am := roots.2.1 _ av
  obtain_dep ⟨w,aw⟩ := (form.2.1.2.2 a).mp am
  have au := (rd_entry_transitive_l tr fu aw).1
  rcases roots.2.2 a av with at' | ⟨i,j,jv,op⟩
  · obtain_dep ⟨e,eu,diff⟩ := cl.exists_l k .diff au au au
    have zero : Num_d 0 e := fun x xe => ((diff x).mp xe).2 ((diff x).mp xe).1
    obtain_dep ⟨p,tag⟩ := I.total a e
    have pu := cl .opair a e a au eu au p (rd_opair_value_l Z.1 tag)
    obtain_dep ⟨H,hu,one⟩ := cl.exists_l k .pair pu pu pu
    refine ⟨a,at',e,H,eu,hu,?_,p,tag,(one p).mpr (.inl rfl)⟩
    intro z zh
    obtain rfl := ((one z).mp zh).elim id id
    exact ⟨a,am,e,eu,tag,.inl ⟨rfl,zero⟩⟩
  · have jr := (op.refs_l I k form).2
    have ib : M.mem i b := op.elim fun _ h => (bound.operands_l I h.1 h.2).1
    have iu := (sb_at_vars_mem_l tr fu op).1
    obtain_dep ⟨q,qt,E,G,eu,gu,prev,edge⟩ := ih j jr jv
    obtain_dep ⟨D,du,ins⟩ := rd_insert_closed_l k cl eu iu
    obtain_dep ⟨p,tag⟩ := I.total a D
    have pu := cl .opair a D a au du au p (rd_opair_value_l Z.1 tag)
    obtain_dep ⟨H,hu,add⟩ := rd_insert_closed_l k cl gu pu
    have lift {j E} (h : Rd_entry_d j E G) : Rd_entry_d j E H :=
      h.elim fun w h => ⟨w,h.1,(add w).mpr (.inl h.2)⟩
    refine ⟨q,qt,D,H,du,hu,?_,p,tag,(add p).mpr (.inr rfl)⟩
    intro z zh
    rcases (add z).mp zh with zg | rfl
    · obtain_dep ⟨s,sm,d,dU,t,body⟩ := prev z zg
      refine ⟨s,sm,d,dU,t,body.imp_right ?_⟩
      rintro ⟨l,lb,v,vs,u,uu,record,h,ok⟩
      exact ⟨l,lb,v,vs,u,uu,record,lift h,ok⟩
    · exact ⟨a,am,D,du,tag,.inr ⟨i,ib,j,jr,E,eu,(sb_at0_read_l tr fu).mpr op,lift edge,
        (ins i).mpr (.inr rfl),fun x h => (ins x).mpr (.inl h),fun x => (ins x).mp⟩⟩

end YesMetaZFC.SetTheory.Internal
