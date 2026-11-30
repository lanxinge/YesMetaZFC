import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 由固定载体名界定所有子集名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 给每个小名称加上全部条件所得的载体名，属于同一包含名称层和偏序的极限秩窗。 -/
theorem co_ng_name_rank_l {δ W B V μ : M.Domain} (rank : V_d I δ W)
    (lim : M.IsLimitOrdinal δ) (BV : M.mem B W) (VV : M.mem V W) (nμ : Ng_name_d M B V μ) :
    M.mem μ W := by
  obtain ⟨U,uW,vU,bU⟩ := v_joint_bound_l I rank VV BV
  refine v_relation_mem_l I rank lim uW (fun q hq => ?_)
  obtain ⟨t,p,h,_,_⟩ := (name_unfold_l M (name_ops_l M Z) B μ).mp nμ.1 q hq
  obtain ⟨tV,_,pB⟩ := (nμ.2 t p).mp ⟨q,h,hq⟩
  exact ⟨t,vU t tV,p,bU p pB,h⟩

/-- 载体值的每个实际子集都可用载体名称的一个子集精确命名。 -/
theorem co_ng_subname_l {B R z V μ τ : M.Domain} (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (g : Generic_d M B R z G)
    (nμ : Ng_name_d M B V μ) {H Y : (extension_l M Z B R z G).Domain}
    (vμ : Qval_d M B R z G μ H) (vτ : Qval_d M B R z G τ Y)
    (sub : (extension_l M Z B R z G).MemberSubset Y H) :
    ∃ t, M.MemberSubset t μ ∧ Qval_d M B R z G t Y := by
  let ρ : Env M 4 := ⟨Fin.cases B (Fin.cases R (Fin.cases z (fun _ => τ))),fun _ => B⟩
  let φ : BinarySchema 4 := {
    code := closedₛ mem_force_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 5) }
  have read a p : φ.denote ρ a p ↔ Mem_force_d M B R z p a τ :=
    readₛ mem_force_sat_l M Z.1 ((ρ.push a).push p) (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 5)
  obtain ⟨S,hS⟩ := ng_source_exists_l M Z B V
  obtain ⟨t,nt,mem,entry⟩ := name_comp_l M Z φ ρ B S (fun a h => ((hS a).mp h).2)
  have tμ : M.MemberSubset t μ := by
    intro q hq
    obtain ⟨a,p,aS,pB,h,_⟩ := (mem q).mp hq
    obtain ⟨r,hr,rm⟩ := (nμ.2 a p).mpr ⟨((hS a).mp aS).1,((hS a).mp aS).2,pB⟩
    exact (kpair_unique_l M Z.1 hr h) ▸ rm
  obtain ⟨U,vt⟩ := name_value_l (R := R) (z := z) (U := G) nt
  have eq : U = Y := (preserves_zf_l O Z g).1.eq_of_same_members U Y (fun x => by
    constructor
    · intro xu
      obtain ⟨a,p,ap,pg,ax⟩ := (qval_mem_l O Z g vt).mp xu
      exact (qval_mem_forcing_l O Z g ax vτ).mp ⟨p,pg,(read a p).mp ((entry a p).mp ap).2.2⟩
    · intro xy
      obtain ⟨a,aV,ax⟩ := (ng_value_l O Z g nμ vμ x).mp (sub x xy)
      obtain ⟨p,pg,pf⟩ := (qval_mem_forcing_l O Z g ax vτ).mpr xy
      exact (qval_mem_l O Z g vt).mpr ⟨a,p,(entry a p).mpr
        ⟨(hS a).mpr ⟨aV,qval_name_l ax⟩,(g.proper p pg).1,(read a p).mpr pf⟩,pg,ax⟩)
  exact ⟨t,tμ,eq ▸ vt⟩

end YesMetaZFC.SetTheory.Pmax
