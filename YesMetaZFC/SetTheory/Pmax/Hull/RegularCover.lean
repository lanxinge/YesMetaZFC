import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround
import YesMetaZFC.SetTheory.HereditaryWeak
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Cantor

/-! # 强极限大遗传片段内部的正则截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 有限原参数同属一个真实正则遗传片段。该片段本身属于原强极限大壳。
    先界住共同传递容器，再在大壳内构造遗传片段并读取外部的精确成员。 -/
theorem mh_regular_cover_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (strong : M.IsStrongLimitCardinal I θ) (hK : H_d I θ K) (src : Smem_d I c K R)
    {n : Nat} (a : Fin n → M.Domain) (aK : ∀ i, M.mem (a i) K) :
    ∃ χ H, M.mem χ θ ∧ M.IsRegularCardinal I χ ∧ M.mem ω χ ∧ M.mem H K ∧ H_d I χ H ∧
      (∀ i, M.mem (a i) H) ∧ ∀ i, M.IsOrdinal (a i) → M.mem (a i) χ := by
  obtain_dep ⟨T,μ,trT,_,μθ,inf,size,memT⟩ := mh_param_bound_l Z hw lim wθ hK a aK
  obtain ⟨χ,hχ⟩ := ZF.exists_hartogsNumber Z I μ
  have reg := ZFC.hartogs_regular_l I CM hw inf hχ
  have wχ := (hχ.2 ω (hw.isOrdinal kp)).mpr inf.2
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z μ
  obtain_dep ⟨ν,νθ,g,gP⟩ := ZF.ordinal_small_bound_l I Z lim.1 (strong.2 μ μθ P pow)
  have not_below (νχ : M.mem ν χ) : False := by
    obtain ⟨f,fν⟩ := (hχ.2 ν (lim.1.mem νθ)).mp νχ
    have cantor := ZF.cardinalLess_powerSet Z I pow
    exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cantor.1 (ZF.exists_compositionInjection Z I gP fν))
  have χθ : M.mem χ θ := by
    rcases hχ.1.trichotomy Z.1 lim.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp χ θ) with eq | h | h
    · exact (not_below ((Z.1.eq_of_same_members χ θ eq).symm ▸ νθ)).elim
    · exact h
    · exact (not_below (hχ.1.transitive θ h ν νθ)).elim
  have χK := ZF.h_ordinal_l I Z lim hK χθ
  have trK := ZF.h_transitive_l I Z hK
  obtain_dep ⟨j,ej,_⟩ := smap_identity_l I Z (c := c) hw
  let L := smdl_structure_l I (R := R) src.1.2.1
  let q : L.Domain := ⟨χ,χK⟩
  let ne : Nonempty {x // M.mem x K} := ⟨q⟩
  have kL := mh_collapse_kp_l CM hw lim wθ hK src src trK ej
  have weak := mh_collapse_weak_ground_l CM hw lim wθ strong hK src src trK ej
  have tq : L.TransitiveSet q := fun x xχ y yx => (smem_member_l I src.1 src.2 y q).mpr
    (hχ.1.transitive x.val ((smem_member_l I src.1 src.2 x q).mp xχ) y.val
      ((smem_member_l I src.1 src.2 y x).mp yx))
  obtain_dep ⟨H,hH⟩ := kp_h_exists_l kL weak.sep weak.power tq
  let ρ : Env (rt_model_l K ne) 2 := ⟨Fin.cases q (fun _ => H),fun _ => q⟩
  have actual : H_d I χ H.val := (mh_h_absolute_l Z hw lim wθ hK ne ρ (.bound 0) (.bound 1) χθ).mp
    ((smem_formula_l I src ne (h_m (.bound 0) (.bound 1)) ρ).mpr
      ((h_sat_l (kp_pair_l kL) kL.1 ⟨ρ.bound,ρ.free⟩ (.bound 0) (.bound 1)).mpr hH))
  obtain_dep ⟨e,ei⟩ := ZF.exists_identityBijection Z I μ
  have μχ := (hχ.2 μ inf.1.1).mpr ⟨e,ei.1⟩
  refine_pack ⟨χ,H.val,χθ,reg,wχ,H.property,actual,
    fun i => (actual _).mpr (ZF.hmem_of_transitive_l I Z trT (memT i) μχ size),?_⟩
  intro i oi
  obtain_dep ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (trT (a i) (memT i))
  obtain_dep ⟨g,gi⟩ := size
  exact (hχ.2 _ oi).mpr (ZF.exists_compositionInjection Z I fi gi)

end YesMetaZFC.SetTheory.Pmax
