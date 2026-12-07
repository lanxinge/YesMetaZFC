import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Pmax.Hull.LosSource
import YesMetaZFC.SetTheory.Pmax.Iteration.UniformTransport
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction
import YesMetaZFC.Model.SetTheory.Embedding.Theory
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 大坍塌中的任意正则遗传根及其迭代像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任一内部正则候选的原生遗传根，在原大壳中的像就是完整的 Hχ。
    因此它在同一背景里有 KP、全内部分离及标记以下的实际统一见证。 -/
theorem mh_candidate_root_l {ω θ K c R N d S j χ X κ e T : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (wN : M.mem ω N)
    (hX : Mh_hereditary_d Z src χ X) (trX : M.TransitiveSet X) (root : Smem_d I e X T)
    (reg : ∀ hχ : M.mem χ N,
      Formula.satisfies (⟨fun _ => ⟨χ,hχ⟩,fun _ => ⟨χ,hχ⟩⟩ : Env (smdl_structure_l I (R := S) src.1.2.1) 1)
        (Formula.isRegularCardinal kpair_convention_l .newest))
    (wχ : M.mem ω χ) (kχ : M.mem κ χ) (kX : M.mem κ X) :
    (smdl_structure_l I (R := T) root.1.2.1).Models KP ∧ Sc_theory_d I ω X T ∧ Sc_uniform_d I ω X T κ := by
  let kp := ZF.modelsKP Z
  have trK := ZF.h_transitive_l I Z hK
  have χN := hX.1
  have xN : M.mem X N := hX.elim fun _ ⟨hA,_⟩ => hA
  obtain_dep ⟨χ',χK,χj⟩ := map.1.1.2.2 χ χN
  obtain_dep ⟨Y,yK,xy⟩ := map.1.1.2.2 X xN
  have κN := trN X (map.1.1.input_mem_of_pairMember xy) κ kX
  obtain_dep ⟨κ',_,κj⟩ := map.1.1.2.2 κ κN
  let q : {a // M.mem a K} := ⟨χ',χK⟩
  let nK : Nonempty {a // M.mem a K} := ⟨q⟩
  let η : Env (rt_model_l K nK) 1 := ⟨fun _ => q,fun _ => q⟩
  let φ : Formula 1 1 := Formula.isRegularCardinal kpair_convention_l .newest
  have rt : Formula.satisfies η φ := by
    apply (smem_formula_l I dst nK φ η).mpr
    exact (smap_source_l I Z hw src.1 dst.1 map φ (Formula.isRegularCardinal_freeClosed _ _ rfl)
      ⟨fun _ => ⟨χ,χN⟩,fun _ => ⟨χ,χN⟩⟩ ⟨η.bound,η.free⟩ (fun _ => χj)).mp (reg χN)
  have regular := (mh_h_regular_absolute_l Z hw lim wθ hK nK q).mp rt
  obtain_dep ⟨μ,μθ,size⟩ := ZF.hmem_size_l I Z ((hK χ').mp χK)
  have χθ : M.mem χ' θ := by
    rcases regular.isCardinal.1.trichotomy Z.1 (lim.1.mem μθ) (KP.difference_exists_d kp)
      (KP.intersection_exists_d kp χ' μ) with same | below | above
    · exact (Z.1.eq_of_same_members χ' μ same).symm ▸ μθ
    · exact lim.1.transitive μ μθ χ' below
    · exact (ZF.cardinal_not_le_member_l I Z regular.isCardinal above size).elim
  obtain_dep ⟨_,_,native⟩ := mh_hereditary_image_l Z hw src dst map χj xy hX
  let ρ : Env (rt_model_l K nK) 2 := ⟨Fin.cases q (fun _ => ⟨Y,yK⟩),fun _ => q⟩
  have hY : H_d I χ' Y := (mh_h_absolute_l Z hw lim wθ hK nK ρ (.bound 0) (.bound 1) χθ).mp
    ((smem_formula_l I dst nK (h_m (.bound 0) (.bound 1)) ρ).mpr native)
  have ww := map.omega_l I Z hw trN trK src dst wN
  have wχ' := (map.member_l I Z hw src dst ww χj).mp wχ
  have kχ' := (map.member_l I Z hw src dst κj χj).mp kχ
  have kY := (map.member_l I Z hw src dst κj xy).mp kX
  obtain_dep ⟨e',T',m',read⟩ := smdl_membership_l I Z ⟨κ',kY⟩
  let target : Smem_d I e' Y T' := ⟨m',read⟩
  have trY := ZF.h_transitive_l I Z hY
  obtain_dep ⟨f,sub,fread⟩ := map.transitive_restrict_l Z wf hw trN trK src dst xy trX trY root target
  have point := (fread κ κ').mpr ⟨kX,κj⟩
  exact ⟨mh_collapse_kp_l CM hw regular.isLimitOrdinal wχ' hY target root trX sub,
    (mh_h_coded_theory_l CM hw regular.isLimitOrdinal wχ' hY target).pull_l I Z hw root.1 target.1 sub,
    mh_collapse_coded_uniform_l CM hw regular wχ' kχ' kχ' hY target root trX sub point⟩

/-- 较早大行完成坍塌后，同一原箭头送出遗传根及其闭性。
    源内 H 的定义与外部完整闭性分别由大行初等性和根限制的初等性保持。 -/
theorem mh_candidate_root_image_l (Z₀ : M.Models ZF) {ω B b R N d S j χ X χ' Y κ κ' c T : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (bt : M.TransitiveSet B) (nt : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) b B R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) d N S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z₀)) ω b d B N j)
    (χj : Rd_entry_d χ χ' j) (Xj : Rd_entry_d X Y j) (κj : Rd_entry_d κ κ' j)
    (hX : Mh_hereditary_d Z₀ src χ X) (trX : M.TransitiveSet X) (kX : M.mem κ X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) c X T)
    (kpX : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z₀)) (R := T) root.1.2.1).Models KP)
    (th : Sc_theory_d (kp_pair_l (ZF.modelsKP Z₀)) ω X T)
    (un : Sc_uniform_d (kp_pair_l (ZF.modelsKP Z₀)) ω X T κ) :
    Mh_hereditary_d Z₀ dst χ' Y ∧ M.TransitiveSet Y ∧ M.mem κ' Y ∧
    ∃ e U f, ∃ target : Smem_d (kp_pair_l (ZF.modelsKP Z₀)) e Y U,
      Smap_d (kp_pair_l (ZF.modelsKP Z₀)) ω c e X Y f ∧ Rd_entry_d κ κ' f ∧
      (smdl_structure_l (kp_pair_l (ZF.modelsKP Z₀)) (R := U) target.1.2.1).Models KP ∧
      Sc_theory_d (kp_pair_l (ZF.modelsKP Z₀)) ω Y U ∧ Sc_uniform_d (kp_pair_l (ZF.modelsKP Z₀)) ω Y U κ' := by
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  have kY := (map.member_l I₀ Z₀ hw src dst κj Xj).mp kX
  let φ : Formula 1 1 := Formula.isTransitive .newest
  have tr := smap_delta_l I₀ Z₀ hw bt nt src dst map φ (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _)
    ⟨fun _ => X,fun _ => X⟩ ⟨fun _ => Y,fun _ => Y⟩ (fun _ => Xj)
  have trY : M.TransitiveSet Y := (Formula.satisfies_isTransitive_iff _ .newest).mp
    (tr.mp ((Formula.satisfies_isTransitive_iff _ .newest).mpr trX))
  obtain_dep ⟨e,U,model,mem⟩ := smdl_membership_l I₀ Z₀ ⟨κ',kY⟩
  let target : Smem_d I₀ e Y U := ⟨model,mem⟩
  obtain_dep ⟨f,sub,read⟩ := map.transitive_restrict_l Z₀ wf hw bt nt src dst Xj trX trY root target
  have point := (read κ κ').mpr ⟨kX,κj⟩
  exact_pack ⟨mh_hereditary_image_l Z₀ hw src dst map χj Xj hX,trY,kY,e,U,f,target,sub,point,
    sub.native_models_l Z₀ hw root.1 model kpX,th.map_l I₀ Z₀ hw root.1 model sub,
    il_uniform_image_l Z₀ hw root.1 model (rf_ext_mem_l I₀ Z₀.1 trX root) (rf_ext_mem_l I₀ Z₀.1 trY target) sub point un⟩

end YesMetaZFC.SetTheory.Pmax
