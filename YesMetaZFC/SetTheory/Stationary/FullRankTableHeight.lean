import YesMetaZFC.SetTheory.Stationary.FullRankTable
import YesMetaZFC.SetTheory.Stationary.FullHeight

/-! # 实际秩编译值的地面序数识别

编译表给出的同支撑秩代表实际取值于 m，故其类属于 J(m)。真实全塔高度定理
再将它识别为唯一低序数副本，供外部扩张中的秩函数下降使用。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local notation "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))

/-- 从实际表读值得到原始商中的秩，并由实际高度计算识别其地面序数。 -/
theorem ft_rank_table_height_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m)
    {T : M.Domain} (table : Fn0_d V V T)
    (read : ∀ f g, Rd_entry_d f g T ↔ M.mem f V ∧ Ft_rank_next_d I V P f g)
    (r : Ft_rep_m I G) (hrV : M.mem r.graph V) (fn : Fn0_d r.condition V r.graph) :
    ∃ (s : Ft_rep_m I G) (jm : (N).Domain) (β : M.Domain),
      s.condition = r.condition ∧ s.support = r.support ∧ M.mem s.graph V ∧
      Rd_entry_d r.graph s.graph T ∧ Fn0_d s.condition m s.graph ∧
      Rk_d NI (ft_class_l Z order generic r) (ft_class_l Z order generic s) ∧
      Ft_image_d Z order generic m jm ∧ (N).mem (ft_class_l Z order generic s) jm ∧
      M.mem β m ∧ Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic s) := by
  obtain ⟨s, same, support, hV, edge, fs, rk⟩ :=
    ft_rank_table_rep_l hZFC hω rank carrier order generic table read r hrV fn
  obtain ⟨jm, image, member⟩ := ft_representative_member_l Z order generic s
    (fn0_function_l (ZF.modelsKP Z) fs)
  obtain ⟨β, hβ, copy⟩ := ((ft_height_exact_l hZFC hω rank carrier order generic above regular strong cofinal image).2.1
    (ft_class_l Z order generic s)).mp member
  exact ⟨s, jm, β, same, support, hV, edge, fs, rk, image, member, hβ, copy⟩

end YesMetaZFC.SetTheory.Stationary
