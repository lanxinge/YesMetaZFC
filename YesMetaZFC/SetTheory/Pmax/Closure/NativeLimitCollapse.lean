import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitImage
import YesMetaZFC.SetTheory.Pmax.Closure.NativeCommonModel
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 同一条件内的规范极限商及实际传递坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 背景传递极限锥覆盖整个目标，故从原商得到的因子满射。
    实际条件对同一份商作 Mostowski 坍塌，保留全部代表的取值方程。 -/
theorem cl_native_limit_collapse_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω α T Q G A p H R c q C S : W.Domain} {d Y V P : M.Domain}
    (nw : M.IsOmega (e ω)) (diag : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e T) (e Q) (e G))
    (system : It_system_d α T Q G A p H R) (limit : Di_limit_d A p H R q C S)
    (model : Smdl_d (kp_pair_l k) c C S) (tr : M.TransitiveSet Y) (sm : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y V)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e Q) (e G) d Y V P) :
    ∃ X j, Wc_iso_d C S X j ∧ e X = Y ∧
      ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P →
        Rd_entry_d a z (e q) → Rd_entry_d x y f → Rd_entry_d z y (e j) := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have s := cl_it_system_image_l K k e ei full system
  have l := cl_di_limit_image_l K k e ei full limit
  have src := image_smdl_l e ei full k K model
  have inc : M.MemberSubset (e α) (e α) := fun _ hi => hi
  have ls i j : Rd_entry_d i j (e T) ↔ M.mem i (e α) ∧ M.mem j (e α) ∧ Rd_entry_d i j (e T) :=
    ⟨fun h => ⟨(diag.order.bound i j h).1,(diag.order.bound i j h).2,h⟩,fun h => h.2.2⟩
  have elem := s.elementary_l Z nw diag inc ls
  obtain ⟨f,m,law⟩ := it_embedding_factor_l Z nw diag inc s elem l src cone.toIt_embedding_d
  have onto y (hy : M.mem y Y) : ∃ z, M.mem z (e C) ∧ Rd_entry_d z y f := by
    obtain ⟨i,g,x,ig,xy⟩ := cone.cover y hy
    have hi := (cone.domain i).mpr ⟨g,ig⟩
    obtain ⟨b,A₀,R₀,ib,ms⟩ := diag.model_l Z hi
    have hx := (cone.elementary i g b A₀ R₀ ig ib ms).1.1.input_mem_of_pairMember xy
    obtain ⟨a,tag⟩ := I.total i x
    have ha := (s.tags.nodes a).mpr ⟨i,x,hi,tag,b,A₀,R₀,ib,ms.1,hx⟩
    obtain ⟨z,hz,az⟩ := l.projection.2.1 a ha
    exact ⟨z,hz,law a i x g z y tag ig az xy⟩
  have iso : Wc_iso_d (e C) (e S) Y f :=
    ⟨tr,fn0_of_function_l K m.1.1,onto,fun a _ b _ z _ az bz => m.1.2 a b z az bz,
      fun a _ b _ u hu v hv au bv => (m.relation_l I Z nw src sm.1 au bv).trans
        ⟨fun h => ((sm.2 u v).mp h).2.2,fun h => (sm.2 u v).mpr ⟨hu,hv,h⟩⟩⟩
  obtain ⟨X,j,col,eX,ej⟩ := cl_collapse_pull_l Z k sep e ei full iso
  exact ⟨X,j,col,eX,ej.symm ▸ law⟩

end YesMetaZFC.SetTheory.Pmax
