import YesMetaZFC.SetTheory.Pmax.Closure.SuccessorBounded
import YesMetaZFC.SetTheory.Pmax.Closure.OrdinalRepresentatives
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive

/-! # 任意真实条件迭代行的单步高度界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 整个源函数池由根箭头搬运。目标中的任意新函数也由内部全称式覆盖。 -/
theorem cl_ordinal_pool_image_l {ω c X R d Y S j κ θ F G : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (map : Smap_d I ω c d X Y j) (kθ : Rd_entry_d κ θ j) (fg : Rd_entry_d F G j)
    (pool : ∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d κ κ f) :
    ∀ g, M.mem g G ↔ M.mem g Y ∧ Fn0_d θ θ g := by
  let φ : Formula 1 3 := .iff (.mem .newest (.bound 1)) (fn0_m (.bound 2) (.bound 2) .newest)
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => κ),fun _ => F⟩
  let η : Env M 2 := ⟨Fin.cases G (fun _ => θ),fun _ => G⟩
  have read {r a f : M.Domain} :
      Formula.satisfies ((⟨Fin.cases a (fun _ => r),fun _ => a⟩ : Env M 2).push f) φ
        ↔ (M.mem f a ↔ Fn0_d r r f) := by
    simp only [φ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1]
    rfl
  have point := (map.forall_delta_l Z hw trX trY src dst φ (by
    simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) (.iff (.mem ..) (fn0_delta_l ..))
    ρ η (Fin.cases fg (fun _ => kθ))).mp fun f fX =>
      read.mpr ((pool f).trans (and_iff_right fX))
  have gY := map.1.1.output_mem_of_pairMember fg
  refine fun g => ⟨fun h => ?_,fun ⟨inY,h⟩ => (read.mp (point g inY)).mpr h⟩
  have inY := trY G gY g h
  exact ⟨inY,(read.mp (point g inY)).mp h⟩

/-- (1.3) 用在任何从真实 Pmax 条件得到的良基行。所需函数池来自条件自身并随根腿运输。 -/
theorem co_successor_height_l {ω Ω z q c X R κ J P j H d Y S l ζ : M.Domain}
    (wf : _root_.WellFounded M.mem) (hw : M.IsOmega ω)
    (Q : Co_pmax_condition_d Z ω Ω z q)
    (src : Co_row_d Z ω c X R κ J P) (map : Smap_d I ω Q.c c Q.D X j)
    (kκ : Rd_entry_d Q.k.val κ j)
    (dst : Smem_d I d Y S) (trY : M.TransitiveSet Y)
    (succ : Il_succ_d I ω c X R κ J H d Y S l) (kζ : Rd_entry_d κ ζ l) :
    M.mem ζ X := by
  obtain_dep ⟨F,fD,pool⟩ := co_ordinal_function_space_l Z Q hw
  obtain_dep ⟨G,gX,fg⟩ := map.1.1.2.2 F fD
  have gp := cl_ordinal_pool_image_l Z hw Q.src src.model Q.transitive src.transitive map kκ fg pool
  have sep : Sep_schema_d (smdl_structure_l I (R := R) src.model.1.2.1) :=
    Co_zf_core_d.separates_l (map.native_models_l Z hw Q.src.1 src.model.1 Q.circle.core)
  exact (cl_successor_ordinal_extension_l Z hw wf src.model dst src.transitive trY src.kappa_mem
    src.ideal_mem src.kp sep src.theory src.uniform succ src.limit.1 src.limit.2.1 kζ gX gp).1

/-- 完整历史中紧接行的临界点属于前一行。整个比较使用原历史的根腿、后继腿和实际滤子。 -/
theorem co_history_successor_height_l {ω Ω z q P α T N G H i k b X R d Y S f g h η ν : M.Domain}
    (wf : _root_.WellFounded M.mem) (hw : M.IsOmega ω) (Q : Co_pmax_condition_d Z ω Ω z q)
    (root : Co_row_d Z ω Q.c Q.D Q.R Q.k.val Q.J.val P)
    (hist : Co_trans_history_d Z ω z Q.c Q.k.val Q.J.val α T N G H)
    (sk : M.SuccessorOf k i) (ib : Rd_entry_d i b N) (kd : Rd_entry_d k d N)
    (src : Smem_d I b X R) (dst : Smem_d I d Y S)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (zf : It_map_d G z i f) (ig : It_map_d G i k g) (zh : It_map_d G z k h)
    (kη : Rd_entry_d Q.k.val η f) (kν : Rd_entry_d Q.k.val ν h) :
    M.mem ν X := by
  have map := hist.diagram.elementary z i f Q.c Q.D Q.R b X R zf hist.first ib Q.src.1 src.1
  obtain_dep ⟨η',J,W,kη',jJ,_,row⟩ := root.image_l Z hw trX src map
  have eq := map.1.1.1.2 Q.k.val η' η kη' kη
  subst η'
  have kα := (hist.diagram.order.bound i k (hist.diagram.map_bound_l Z ig)).2
  obtain_dep ⟨U,_,step⟩ := hist.steps.2 k i kα sk
  have one := step f η J b X R d Y S g zf kη jJ ib src.1 kd dst.1 ig
  obtain_dep ⟨v,_,ηv⟩ := (one.arrow_l Z).2.1.1.2.2 η row.kappa_mem
  have eq := (hist.diagram.elementary z k h Q.c Q.D Q.R d Y S zh hist.first kd Q.src.1 dst.1).1.1.1.2
    Q.k.val v ν (hist.diagram.comp z i k f g h zf ig zh Q.k.val η v kη ηv) kν
  exact eq ▸ co_successor_height_l Z wf hw Q row map kη dst trY one ηv

end YesMetaZFC.SetTheory.Pmax
