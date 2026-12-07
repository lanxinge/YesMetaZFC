import YesMetaZFC.SetTheory.Stationary.CountableCaptureHull
import YesMetaZFC.SetTheory.Stationary.FullSupportDense
import YesMetaZFC.SetTheory.Stationary.FullNormal

/-! # 捕获条件的平稳常值纤维 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

private set_predicate Ch_select_d / ch_select_m (e z s) in M :=
  ⟪s ∈ e ∧ s ∈ z ∧ (∃ t ∈ s, Ch_hit_d(s,z,t))⟫

/-- 正规性把逐点捕获的选择压成同一低秩条件，纤维仍在原加强中。 -/
theorem ft_capture_lower_l {ω δ κ V K U c e r : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (rK : V_d I κ K) (inside : M.MemberSubset e K)
    (uc : M.IsUnionOf U c) (cover : M.MemberSubset K U) (hr : Ft_cond_d I ω V r)
    (rc : Ft_le_d r c)
    (points : ∀ z, M.mem z r → ∀ q, M.mem q c → Sp_inter_d U z q → Ch_capture_d e q)
    (legal : ∀ s, M.mem s e → Ft_cond_d I ω V s) :
    ∃ s B, M.mem s e ∧ Ft_cond_d I ω V B ∧ M.MemberSubset B r ∧ Ft_le_d B r ∧ Ft_le_d B s := by
  obtain_dep ⟨X,U',ux,uu,sub,trace⟩ := rc
  have eq := uu.eq Z.1 uc
  subst U'
  have ⟨_,Y,T,uy,stat⟩ := hr
  have eq := ux.eq Z.1 uy
  subst Y
  have support {s Q} (se : M.mem s e) (union : M.IsUnionOf Q s) : M.MemberSubset Q U := by
    have qK := ft_support_mem_l I Z rK (inside s se) union
    exact fun x hx => cover x (v_transitive_l I rK Q qK x hx)
  let ρ : Env M 1 := ⟨fun _ => e,fun _ => e⟩
  let φ : BinarySchema 1 := {code := closedₛ ch_select_m (.bound 2) (.bound 1) .newest}
  have read z s : φ.denote ρ z s ↔ M.mem s e ∧ M.mem s z ∧ ∃ t, M.mem t s ∧ Ch_hit_d s z t :=
    readₛ ch_select_sat_l ..
  obtain_dep ⟨f,hf,law⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := r) (Y := X) (by
    intro z zr
    obtain_dep ⟨q,qc,cap⟩ := trace z zr
    obtain_dep ⟨s,se,sq,t,ts,hit⟩ := points z zr q qc cap
    obtain_dep ⟨_,Q,_,union,_⟩ := legal s se
    have sQ := support se union
    have sz := ((cap s).mp sq).1
    refine ⟨s,(ux s).mpr ⟨z,zr,sz⟩,(read z s).mpr ⟨se,sz,t,ts,?_,hit.2.1,?_⟩⟩
    · exact fun x hx => ((cap x).mp (hit.1 x hx)).1
    · exact fun b bs x xb xz => hit.2.2 b bs x xb ((cap x).mpr ⟨xz,sQ x ((union x).mpr ⟨b,bs,xb⟩)⟩))
  obtain_dep ⟨s,B,_,statB,fiber⟩ := fs_normal_l I zC hw stat hf (fun z s zs => ((read z s).mp (law z s zs)).2.1)
  have br : M.MemberSubset B r := fun z hz => ((fiber z).mp hz).1
  obtain_dep ⟨bcond,below⟩ := ft_stationary_refine_l I Z hw rank hr ux br statB
  have readB z (hz : M.mem z B) := (read z s).mp (law z s ((fiber z).mp hz).2)
  obtain_dep ⟨z,hz⟩ := statB.2.2.1
  have se := (readB z hz).1
  obtain_dep ⟨_,Q,_,union,_⟩ := legal s se
  refine_pack ⟨s,B,se,bcond,br,below,X,Q,statB.union_l I Z hw,union,fun x hx => sub x (support se union x hx),?_⟩
  intro w hw'
  obtain_dep ⟨_,_,t,ts,hit⟩ := readB w hw'
  refine ⟨t,ts,fun x => ⟨fun hx => ⟨hit.1 x hx,(union x).mpr (hit.2.1 x hx)⟩,?_⟩⟩
  rintro ⟨xw,xQ⟩
  obtain_dep ⟨b,bs,xb⟩ := (union x).mp xQ
  exact hit.2.2 b bs x xb xw

end YesMetaZFC.SetTheory.Stationary
