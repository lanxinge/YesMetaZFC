import YesMetaZFC.SetTheory.Ord.GapShift
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder
import YesMetaZFC.SetTheory.FunctionImage

/-! # 反拉有限支撑时的严格下降
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {κ a b f g x y i j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

namespace Ot_shift_d
variable (s : Ot_shift_d I κ a b f) (ok : M.IsOrdinal κ)
include Z s ok

/-- 非固定支撑的最大活动坐标不可能留在原像中。 -/
theoremₛ support_lt_l {ω p q r} (hw : M.IsOmega ω) (fin : Finite_d I ω p)
    (pk : M.MemberSubset p κ) (qk : M.MemberSubset q κ) (im : Ev_image_d I f q p) (rp : M.mem r p)
    (move : ¬ M.PairMember I r r f) : Op_lt_d q p := by
  obtainₛ D, read := ⟪z ∈ p | ¬ ⟨z,z⟩[_] ∈ f⟫ using I
  have sub : M.MemberSubset D p := fun z zd => ((read z).mp zd).1
  obtain_dep ⟨t, td, top⟩ := ZF.finite_max_l I Z hw ok (ZF.finite_subset_l I Z fin sub)
    (fun z zd => pk z (sub z zd)) ⟨r,(read r).mpr ⟨rp,move⟩⟩
  have fn := s.map_l I
  have below z (zq : M.mem z q) (nz : ¬ M.PairMember I z z f) : M.mem z t := by
    obtain_dep ⟨w, wk, zw⟩ := fn.2.2 z (qk z zq)
    have ne : z ≠ w := fun eq => nz (eq.symm ▸ zw)
    have wp := (im w).mpr ⟨z,zq,zw⟩
    have wd := (read w).mpr ⟨wp, fun ww => ne ((s.inject_l I Z ok).2 z w w zw ww)⟩
    have lt := ((ok.compare_eq_l Z.1 (fn.input_mem_of_pairMember zw) wk).resolve_left ne).resolve_right
      (s.no_drop_l I Z ok zw)
    exact (top w wd).elim (fun wt => (ok.mem (pk t (sub t td))).transitive w wt z lt)
      (fun eq => eq ▸ lt)
  exact ⟨t,sub t td,fun tq => KP.mem_irrefl_d k t (below t tq ((read t).mp td).2),
    fun z zq np => below z zq (fun zz => np ((im z).mpr ⟨z,zq,zz⟩))⟩

end Ot_shift_d

end YesMetaZFC.SetTheory
