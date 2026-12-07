import YesMetaZFC.SetTheory.Stationary.FullCountableCondition
import YesMetaZFC.SetTheory.Stationary.CountableProjection
import YesMetaZFC.SetTheory.Stationary.FullOmegaFine
import YesMetaZFC.SetTheory.Stationary.FullTowerSeed
import YesMetaZFC.Model.Forcing.Ground.CountableDense
import YesMetaZFC.Model.Forcing.Boolean.NameQuotient

/-! # 全平稳塔在一个可数点条件下吸收低秩集合力迫

让条件的支撑覆盖原偏序的全部稠密集，且每个点包含指定的地面可数集。
其地面子集的常值像因此恰由地面成员的常值像组成。塔泛型使支撑可数，
于是从给定正条件出发在塔扩张中构造原偏序的地模型泛型。
由这一泛型的实际名字取布尔商，并沿二步同构保留地模型的规范值。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem ft_absorb_l {ω δ V P R Q T w K : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wv : M.mem ω V)
    (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (O : Cond_order_d M Q T w) (qv : M.mem Q V)
    (kv : M.mem K V) (small : M.CardinalLessOrEqual I K ω) :
    ∃ a, M.mem a P ∧ ∀ {G : M.Domain → Prop} (g : Generic_d M P R P G), G a →
      (∀ X, M.MemberSubset X K → ∀ p, Ft_image_d Z order g X p → ∀ q,
        ft_member_d Z order g q p ↔ ∃ x, M.mem x X ∧ Ft_image_d Z order g x q) ∧
      ∀ {p}, M.mem p Q → p ≠ w →
      ∃ (H : M.Domain → Prop) (h : Generic_d M Q T w H), H p ∧
      ∃ c, H c ∧
      let E := extension_l M Z Q T w H
      ∃ j : M.Domain → E.Domain, (∀ x t, Check_d M c x t → Qval_d M Q T w H t (j x)) ∧
        ∃ (D S : E.Domain) (K : E.Domain → Prop),
          Cond_order_d E D S D ∧ Generic_d E D S D K ∧
          Miso_over_d (extension_l M Z P R P G)
            (extension_l E (preserves_zf_l O Z h) D S D K)
            (Gval_d M P R P G) (fun x => Gval_d E D S D K (j x)) := by
  obtain_dep ⟨D,family⟩ := dense_family_l Z Q T w
  obtain ⟨Q₀,power⟩ := ZF.exists_powerSet Z Q
  have dv := v_subset_mem_l I rank (v_power_mem_l I rank lim qv power) (B := D)
    (fun E hE => (power E).mpr (fun p hp => (((family E).mp hE).1 p hp).1))
  obtain_dep ⟨Y,yv,dy,wy⟩ := v_joint_bound_l I rank dv wv
  obtain_dep ⟨X,xv,yx,kx⟩ := v_joint_bound_l I rank yv kv
  have dx : M.MemberSubset D X := fun x hx => yx x (dy x hx)
  have wx : M.MemberSubset ω X := fun x hx => yx x (wy x hx)
  obtain_dep ⟨S,A,_,stat⟩ := cs_all_exists_l I C hw X
  obtain_dep ⟨a,stationary,fine⟩ := fs_countable_fine_l Z hw stat.1 wx kx small
  obtain_dep ⟨B,pow⟩ := ZF.exists_powerSet Z X
  have av := v_subset_mem_l I rank (v_power_mem_l I rank lim xv pow)
    (fun x (hx : M.mem x a) => (pow x).mpr (stationary.2.1 x hx))
  have union := stationary.union_l I Z hw
  refine ⟨a,(carrier a).mpr ⟨av,X,S,union,stationary⟩,?_⟩
  intro G g ga
  refine ⟨fun X sub p image => ft_full_seed_l C hw rank carrier order g ga union
    (fun x hx n hn => ((fine x).mp hx).2.2 n (sub n hn)) image,?_⟩
  intro p hp nz
  let L := ft_order_l Z carrier order
  let N := extension_l M Z P R P G
  let ZN := preserves_zf_l L Z g
  let J := kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨e,check,full,inj⟩ := check_map_l L Z g ga
  have ground x := (gval_check_map_l L Z g ga e check x (e x)).mpr rfl
  have hwN := image_omega_l (hEN := ZN.1) e inj full Z (internal_foundation_l L Z g) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP ZN) Y (e ω))
  obtain_dep ⟨i,hi⟩ := ft_countable_condition_l C hw rank (Ft_carrier_d.refines_l I carrier) order L g ga union wx
    (fun x hx => stat.2 x ((fine x).mp hx).1) e inj full ground
  obtain ⟨k,hk⟩ := ZF.exists_inclusionInjection ZN J (source := e D) (target := e X) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (full D y).mp hy
    exact (full X _).mpr ⟨x,dx x hx,rfl⟩)
  obtain_dep ⟨Y,pY,bound,small⟩ := gg_countable_dense_l (ZF.modelsKP Z) ZN e inj full O family hwN
    (ZFC.dc_l J (preserves_zfc_l L C g) hwN) (ZF.exists_compositionInjection ZN J hk hi) hp nz
  -- 对实际小泛型取商，再由真值引理从其名字读回起始条件 p。
  obtain_dep ⟨τ,_,value⟩ := value_name_l Y
  obtain_dep ⟨b,_,_,_,_,_,_,_,_,_,gb,data,_⟩ :=
    gn_value_complete_l Z L O g ga value e inj full check small bound
  obtain_dep ⟨H,h,read,_,_,_,_,_,_,_,_,_,_,_,c,hc,j,_,_,jc,D',_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,J',_,_,_,_,O',g',_,_,_,_,_,_,_,iso⟩ := data.quotient_l Z g gb
  obtain_dep ⟨n,cn,_,_⟩ := zf_check_l M Z (g.proper a ga).1 p
  have pH := (read p).mpr ⟨n,cn,(qval_mem_forcing_l L Z g (check p n cn) value).mpr pY⟩
  exact_pack ⟨H,h,pH,c,hc,j,jc,D',J',_,O',g',iso⟩

end YesMetaZFC.SetTheory.Stationary
