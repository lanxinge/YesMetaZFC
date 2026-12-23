import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWellFoundedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 传递层内的规范良序与序数编号
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
variable {X Y c R f g P x y a r A h p β N : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在传递的 KP 加分离模型中计算任意良基关系的坍塌。
允许不同节点坍到同一个值，传出的证书只用有界递归等式。 -/
theoremₛ rt_relation_collapse_l (e : Extensional M)
    (tr : M.TransitiveSet Y) (ne : Nonempty {x // M.mem x Y})
    (l : (rt_model_l Y ne).Models KP) (sep : Sep_schema_d (rt_model_l Y ne))
    (xy : M.mem X Y) (ry : M.mem R Y) (wf : Wf_rel_d X R) :
    ∃ a f, M.mem a Y ∧ M.mem f Y ∧ Wc_map_d X R a f := by
  let N := rt_model_l Y ne
  let c : N.Domain := ⟨X,xy⟩
  let r : N.Domain := ⟨R,ry⟩
  have low : Wf_rel_d c r := image_wf_reflect_l Subtype.val (rt_model_full_l tr ne) wf
  haveₛ⟨a,f,fn,graph,ran,ta⟩ := wc_collapse_l l sep low
  have old : Wc_map_d c r a f := ⟨ta,fn,fun x hx =>
    ((ran x).mp hx).imp fun p h => ⟨(fn.bound_l h).1,h⟩,
    fun p _ x _ px y _ => (graph.2 p x px).2.2 y⟩
  have out : Wc_map_d X R a.val f.val :=
    wc_image_l l.1 e Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne) old
  exact ⟨a.val,f.val,a.property,f.property,out⟩

/-- 在含原良序的传递 KP 加分离模型内计算塌缩图。传出有界递归等式，
再在背景中识别序型和单射性。 -/
theoremₛ rt_order_bijection_l (tr : M.TransitiveSet Y) (ne : Nonempty {x // M.mem x Y})
    (l : (rt_model_l Y ne).Models KP) (sep : Sep_schema_d (rt_model_l Y ne))
    (xy : M.mem X Y) (ry : M.mem R Y) (well : M.IsSetCodedWellOrder I R X) :
    ∃ a f, M.mem a Y ∧ M.mem f Y ∧ M.IsWellOrderType I R X a ∧ M.IsOrdinal a ∧
      M.IsSetBijectionFromTo I f X a := by
  have wf : Wf_rel_d X R := by
    intro A sub pos
    haveₛ⟨x,xa,first⟩ := well.least _ sub pos
    refine ⟨x,xa,?_⟩
    intro y ya yx
    have xx := sub _ xa
    apply well.linear.2.1.1 _ xx
    rcases first _ ya with same | lt
    · exact (Z.1.eq_of_same_members x y same).symm ▸ yx
    exact well.linear.2.1.2 _ xx _ (sub _ ya) _ xx lt yx
  haveₛ⟨a,f,ay,fy,out⟩ := rt_relation_collapse_l Z.1 tr ne l sep xy ry wf
  have ff := fn0_function_l k out.function
  have rec' : M.IsWellOrderCollapseFunction I f R X X :=
    ⟨ff.1,ff.2.1,Structure.IsRelationInitialSegment.refl I R X,
      fun x _ y xy => (out.graph_l.2 x y xy).2.2⟩
  have typ : M.IsWellOrderType I R X a :=
    ⟨f,rec',fun x => ⟨fun xa => (out.onto _ xa).imp fun _ h => h.2,
      fun ⟨_,p⟩ => (out.function.bound_l p).2⟩⟩
  exact ⟨a,f,ay,fy,typ,typ.isOrdinal Z I well,
    ⟨ff,rec'.isSetInjective Z I well⟩,out.onto⟩

/-- 无须在 KP 模型里使用选择公理。规范序已由给定 Jensen 层提供。 -/
theoremₛ ja_internal_bijection_l (ob : M.IsOrdinal β) (ly : Ja_value_d P β Y)
    (ne : Nonempty {x // M.mem x Y}) (l : (rt_model_l Y ne).Models KP)
    (sep : Sep_schema_d (rt_model_l Y ne)) (xy : M.mem X Y) :
    ∃ a f, M.mem a Y ∧ M.IsOrdinal a ∧ M.mem f Y ∧ M.IsSetBijectionFromTo I f a X := by
  haveₛ⟨R,ry,well⟩ := ja_bounded_order_l Z ob ly xy
  haveₛ⟨a,g,ay,gy,_,oa,bij⟩ :=
    rt_order_bijection_l Z (ja_value_trans_l (ZF.models_kpi_l Z) ly) ne l sep xy ry well
  haveₛ⟨f,fy,inv,_⟩ := ja_inverse_bij_l Z ob ly xy ay gy bij
  exact ⟨a,f,ay,oa,fy,inv⟩

end YesMetaZFC.SetTheory.InnerModel
