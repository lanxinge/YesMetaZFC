import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredHull
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation
import YesMetaZFC.SetTheory.FunctionImage

/-! # 相对闭集在较低活动层中的程序闭性

较大闭集中只要含有小层 X 和测度序数 θ，便含有每张无参数程序图。
故与 X 的交对各级运算同时封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {θ n W : M.Domain}

theoremₛ Ra_measured_m.inter_l (t : Ra_measured_m k ω θ A X Y P)
    (cl : Ra_closed_d A U) (xu : M.mem X U) (tu : M.mem θ U)
    (cap : ∀ x, M.mem x H ↔ M.mem x U ∧ M.mem x X) : Ra_mclosed_d X P n H := by
  have p x h := ((cap x).mp h).1
  have q x h := ((cap x).mp h).2
  refine ⟨q,?_,?_⟩
  · intro o a b c ah bh ch z op
    exact (cap z).mpr ⟨cl.1 o a b c (p a ah) (p b bh) (p c ch) z op,
      (t.base_l Z).closed o a b c (q a ah) (q b bh) (q c ch) z op⟩
  · intro F nf x xh y xy
    have fn := t.bound_l Z nf
    exact (cap y).mpr ⟨cl.1.value_l k (t.local_l Z cl xu tu nf) (p x xh) (fn0_function_l k fn).1 xy,
      (fn.bound_l xy).2⟩

theoremₛ Ra_fin_map_d.measured_range_l {b} (m : Ra_fin_map_d k V B D A f)
    (cl : Ra_closed_d B V) (t : Ra_measured_m k ω θ A X Y P)
    (wx : Rd_entry_d W X f) (bt : Rd_entry_d b θ f) (im : Ev_image_d I f W H) :
    Ra_mclosed_d X P n H := by
  obtainₛ U,ran := ⟪ranₛ(f)⟫ via m.inject.1
  apply t.inter_l Z (m.closed_image_l Z cl ran) ((ran X).mpr ⟨W,wx⟩) ((ran θ).mpr ⟨b,bt⟩)
  intro z
  refine (im z).trans ⟨?_,?_⟩
  · rintro ⟨a,aw,az⟩
    exact ⟨(ran z).mpr ⟨a,az⟩,(m.member az wx).mp aw⟩
  · rintro ⟨zu,zx⟩
    obtain_dep ⟨a,az⟩ := (ran z).mp zu
    exact ⟨a,(m.member az wx).mpr zx,az⟩

end YesMetaZFC.SetTheory.InnerModel
