import YesMetaZFC.Model.Forcing.Proper.Elementary.Inverse
import YesMetaZFC.Model.Forcing.Proper.Generic.Member
import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.TwoStep.Generic.DenseImage
import YesMetaZFC.Model.Forcing.Proper.Master.Name
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.TwoStep.Presentation
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

section _merged_0_Image
/-! # 二步稠密集在 N[G] 中的真实见证

稠密集的第二阶段名称就是其坐标反向图。初等性把该图取到 N，主条件下的
原子成员见证再把 N[G] 中的像点还原为 D∩N 的实际二步条件。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}

theorem two_step_inverse_name_l (hZF : M.Models ZF) (h : Two_step_d M B R z b A T W C S)
    {D F} (hD : M.MemberSubset D C) (hF : Inv_graph_d M D F) : Name_d M B F := by
  apply (name_unfold_l M (name_ops_l M hZF) B F).mpr
  intro v hv
  obtain_dep ⟨a, p, hvap⟩ := hF.1 v hv
  obtain_dep ⟨x, hx, hxD⟩ := (hF.2 a p).mp ⟨v, hvap, hv⟩
  have hc := (two_step_mem_l h hx).mp (hD x hxD)
  exact_pack ⟨a, p, hvap, hc.2.1.1, W, hc.1, h.closed⟩

theorem two_step_inverse_value_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {U}
    (hU : Generic_d M B R z U) {D F} (hD : M.MemberSubset D C) (hF : Inv_graph_d M D F)
    {Y : (extension_l M hZF B R z U).Domain} (hY : Qval_d M B R z U F Y) :
    ∀ y, y ∈ Y ↔ ∃ x p s, M.mem x C ∧ M.mem x D ∧ U p ∧ KPair_d M x p s ∧ Qval_d M B R z U s y := by
  intro y
  constructor
  · intro hy
    obtain_dep ⟨s, p, hsp, hp, hs⟩ := (qval_mem_l O hZF hU hY).mp hy
    obtain_dep ⟨x, hx, hxD⟩ := (hF.2 s p).mp hsp
    exact_pack ⟨x, p, s, hD x hxD, hxD, hp, hx, hs⟩
  · rintro ⟨x, p, s, _, hxD, hp, hx, hs⟩
    exact (qval_mem_l O hZF hU hY).mpr ⟨s, p, (hF.2 s p).mpr ⟨x, hx, hxD⟩, hp, hs⟩

theorem two_step_image_dense_set_l (O : Cond_order_d M B R z) (hZF : M.Models ZF) {U}
    (hU : Generic_d M B R z U) (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hb : U b)
    {Q V Y : (extension_l M hZF B R z U).Domain} (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T V)
    {D} (hD : Dense_set_d M C S C D)
    (hY : ∀ y, y ∈ Y ↔ ∃ x p s, M.mem x C ∧ M.mem x D ∧ U p ∧ KPair_d M x p s ∧ Qval_d M B R z U s y) :
    Dense_set_d (extension_l M hZF B R z U) Q V Q Y := by
  let E := extension_l M hZF B R z U
  have ne {x : E.Domain} (hx : x ∈ Q) : x ≠ Q := fun he => KP.mem_irrefl_d
    (ZF.modelsKP (preserves_zf_l O hZF hU)) Q (he ▸ hx)
  refine ⟨?_, fun y hy _ => ?_⟩
  · intro y hy
    obtain_dep ⟨x, p, s, hx, _, hp, hxp, hs⟩ := (hY y).mp hy
    have hyQ := (two_step_fiber_l O hZF hU h hb hA y).mpr ⟨x, p, s, hx, hp, hxp, hs⟩
    exact ⟨hyQ, ne hyQ⟩
  · obtain_dep ⟨x, p, s, hx, hp, hxp, hs⟩ := (two_step_fiber_l O hZF hU h hb hA y).mp hy
    have hyy := (rel_force_truth_l O hZF hU hs hs hT).mp
      ⟨p, hp, ((two_step_le_l h hx hx hxp hxp).mp (L.refl x hx)).2⟩
    obtain_dep ⟨v, hv, hvy, hvY⟩ := two_step_image_dense_l O hZF hU h L hA hT hY hx hxp hp hs
      (fun r hr => hD.2 r hr.1 hr.2.1) y ⟨hy, hyy⟩
    exact ⟨v, ⟨hv, ne hv, hvy⟩, hvY⟩

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- N[G] 中的稠密像点，来自 D∩N 的条件且其首坐标仍在原泛型中。 -/
theorem two_step_image_pick_l {ω χ H c J d N K D F q} (O : Cond_order_d M B R z) {U}
    (hU : Generic_d M B R z U) (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ)
    (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hS : Ssub_d I c d H J N K) (he : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N)
    (hF : Inv_graph_d M D F) (hFN : M.mem F N) (hm : Mstr_d M B R z N q) (hq : U q)
    {Z Y y : (extension_l M hZF B R z U).Domain} (hZ : ∀ x, x ∈ Z ↔ Ng_mem_d M B R z U N x)
    (hY : Qval_d M B R z U F Y) (hyZ : y ∈ Z) (hyY : y ∈ Y) :
    ∃ x p s, M.mem x N ∧ M.mem x D ∧ U p ∧ KPair_d M x p s ∧ Qval_d M B R z U s y := by
  obtain_dep ⟨t, htN, hty⟩ := (hZ y).mp hyZ
  obtain_dep ⟨s, p, hsN, hpN, hsp, hp, hs⟩ := ng_member_pick_l hZFC hω hχ hωχ hH hJ O hU
    hS he hB hR hz htN hFN hm hq hty hY hyY
  obtain_dep ⟨x, hx, hxD⟩ := (hF.2 s p).mp hsp
  exact_pack ⟨x, p, s, selem_kpair_closed_l hZFC hω hχ hωχ hH hJ hS he hpN hsN hx, hxD, hp, hx, hs⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Image

section _merged_1_Witness
/-! # 二步主条件的稠密见证提升

首阶段主条件把第二阶段稠密像中的 N[G] 见证取回 D∩N；第二阶段主条件提供
共同加强，再由实际二步共同加强定理回到地模型条件。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u

variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
include O

/-- 每个接受下方首坐标的泛型，给出地模型中真实的 D∩N 相容见证。 -/
theorem two_step_master_hit_l {ω χ H c J d N K q t μ v r p s D} {U}
    (hU : Generic_d M B R z U) (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ)
    (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N K) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N)
    (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
    (hv : M.mem v C) (hvq : KPair_d M v q t) (hr : Below_d M C S C r v) (hrp : KPair_d M r p s)
    (hm : Mstr_d M B R z N q) (hμ : Ng_name_d M B N μ)
    (hForce : Forces_d M B R z mstr_body_m (mstr_env_l A T μ t) q) (hpU : U p)
    (hDN : M.mem D N) (hD : Dense_set_d M C S C D) :
    ∃ x, M.mem x D ∧ M.mem x N ∧ Cmp_d M C S C r x := by
  let E := extension_l M hZF B R z U
  have haN : Name_d M B A := ⟨W, h.root, h.closed⟩
  have hvt := (two_step_mem_l h hvq).mp hv
  have hrs := (two_step_mem_l h hrp).mp hr.1
  have htN : Name_d M B t := ⟨W, hvt.1, h.closed⟩
  have hsN : Name_d M B s := ⟨W, hrs.1, h.closed⟩
  have hle := (two_step_le_l h hr.1 hv hrp hvq).mp hr.2.2
  have hqU := hU.upward p q hpU hm.1 hle.1.2.2
  have hbU := hU.upward q b hqU h.base hvt.2.1.2.2
  obtain_dep ⟨Q, hQ⟩ := name_value_l (R := R) (z := z) (U := U) haN
  obtain_dep ⟨V, hV⟩ := name_value_l (R := R) (z := z) (U := U) hT
  obtain_dep ⟨Z, hZ⟩ := name_value_l (R := R) (z := z) (U := U) hμ.1
  obtain_dep ⟨a, ha⟩ := name_value_l (R := R) (z := z) (U := U) htN
  obtain_dep ⟨a', ha'⟩ := name_value_l (R := R) (z := z) (U := U) hsN
  have hval : Env_val_d hZF (mstr_env_l A T μ t) (mstr_env_l Q V Z a) := by
    intro u
    cases u with
    | free _ => exact hQ
    | bound i => exact Fin.cases ha (Fin.cases hZ (Fin.cases hV (fun _ => hQ))) i
  have haMaster : Mstr_d E Q V Q Z a := (mstr_sat_l E (extension_ext_l O hZF hU) _ _ _ _ _ _).mp
    ((forcing_truth_l O hZF hU mstr_body_m mstr_body_closed_l _ _ hval).mp ⟨q, hqU, hForce⟩)
  obtain_dep ⟨F, hFN, hF⟩ := selem_inverse_l hZFC hω hχ hωχ hH hJ hSub hElem hDN
  have hDC : M.MemberSubset D C := fun x hx => (hD.1 x hx).1
  have hFn := two_step_inverse_name_l hZF h hDC hF
  obtain_dep ⟨Y, hY⟩ := name_value_l (R := R) (z := z) (U := U) hFn
  have hImage := two_step_inverse_value_l O hZF hU hDC hF hY
  have hYdense := two_step_image_dense_set_l O hZF hU h L hbU hQ hV hD hImage
  have hYinZ := (ng_value_l O hZF hU hμ hZ Y).mpr ⟨F, hFN, hY⟩
  have ha'Q := (qval_mem_forcing_l O hZF hU ha' hQ).mp ⟨p, hpU, hrs.2.2⟩
  have ha'ne : a' ≠ Q := fun he => KP.mem_irrefl_d (ZF.modelsKP (preserves_zf_l O hZF hU)) Q (he ▸ ha'Q)
  have ha'a := (rel_force_truth_l O hZF hU ha' ha hV).mp ⟨p, hpU, hle.2⟩
  obtain_dep ⟨y, hyY, hyZ, u, hua', huy⟩ := haMaster.2.2 Y hYinZ hYdense a' ⟨ha'Q, ha'ne, ha'a⟩
  obtain_dep ⟨x, k, l, hxN, hxD, hkU, hxk, hl⟩ := two_step_image_pick_l hZFC O hU hω hχ hωχ hH hJ hSub hElem
    hB hR hz hF hFN hm hqU (ng_value_l O hZF hU hμ hZ) hY hyZ hyY
  obtain_dep ⟨j, _, _, _, _, _, hjr, hjx⟩ := two_step_common_l O hZF hU h L hQ hV hr.1 (hDC x hxD)
    hrp hxk hpU hkU ha' hl hua'.1 hua'.2.2 huy
  exact_pack ⟨x, hxD, hxN, j, hjr, hjx.2.2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Witness

section _merged_2_Composition
/-! # 二步主条件的合成

将任意稠密集及任意下方条件一起反射到可数地模型，再在首坐标上取泛型。
泛型中的稠密见证已由前一模块证明可取回 D∩N，因此反射得到原模型的主条件。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
include O

/-- 首阶段 N 主条件与被迫的 N[G] 主条件合成为实际二步 N 主条件。 -/
theorem two_step_master_l {ω χ H c J d N K q t μ v} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N K) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N)
    (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
    (hv : M.mem v C) (hvq : KPair_d M v q t) (hm : Mstr_d M B R z N q) (hμ : Ng_name_d M B N μ)
    (hForce : Forces_d M B R z mstr_body_m (mstr_env_l A T μ t) q) : Mstr_d M C S C N v := by
  refine ⟨hv, (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) C (he ▸ hv)), fun D hDN hD r hr => ?_⟩
  obtain_dep ⟨p, s, hrp, _, hpb, _⟩ := (h.conditions r).mp hr.1
  -- 参数由偏序、迭代、内部模型、主条件、待处理的下方条件及稠密集组成。
  let ρP : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push A
  let ρ₀ : Env M 9 := (((ρP.push T).push W).push C).push S
  let ρ₁ : Env M 17 := (((((((ρ₀.push ω).push χ).push H).push c).push J).push d).push N).push K
  let ρ : Env M 25 := (((((((ρ₁.push q).push t).push μ).push v).push r).push p).push s).push D
  let es : Fin 4 → Term 25 := Fin.cases (.bound 6) (Fin.cases (.bound 5) (Fin.cases (.bound 19) (fun _ => .bound 20)))
  let model : Formula 1 25 := .conj (Formula.isOmega (.bound 15))
    (.conj (Formula.isRegularCardinal kpair_convention_l (.bound 14))
    (.conj (.mem (.bound 15) (.bound 14))
    (.conj (h_m (𝒞 := kpair_convention_l) (.bound 14) (.bound 13))
    (.conj (smem_m (𝒞 := kpair_convention_l) (.bound 12) (.bound 13) (.bound 11))
    (.conj (ssub_m (𝒞 := kpair_convention_l) (.bound 12) (.bound 10) (.bound 13) (.bound 11) (.bound 9) (.bound 8))
    (.conj (selem_m (𝒞 := kpair_convention_l) (.bound 15) (.bound 12) (.bound 10))
    (.conj (.mem (.bound 24) (.bound 9))
    (.conj (.mem (.bound 23) (.bound 9)) (.mem (.bound 22) (.bound 9))))))))))
  let step : Formula 1 25 := .conj
    (two_step_m (.bound 24) (.bound 23) (.bound 22) (.bound 21) (.bound 20) (.bound 19) (.bound 18) (.bound 17) (.bound 16))
    (.conj (cond_order_m (.bound 17) (.bound 16) (.bound 17))
    (.conj (name_m (.bound 24) (.bound 19))
    (.conj (.mem (.bound 4) (.bound 17))
    (.conj (kpair_m (.bound 4) (.bound 7) (.bound 6))
    (.conj (below_m (.bound 17) (.bound 16) (.bound 17) (.bound 3) (.bound 4))
      (kpair_m (.bound 3) (.bound 2) (.bound 1)))))))
  let master : Formula 1 25 := .conj (mstr_m (.bound 24) (.bound 23) (.bound 22) (.bound 9) (.bound 7))
    (.conj (ng_name_m (.bound 24) (.bound 9) (.bound 5))
    (.conj (force_at_m mstr_body_m es (.bound 24) (.bound 23) (.bound 22) (.bound 7))
    (.conj (.mem (.bound 0) (.bound 9)) (dense_set_m (.bound 17) (.bound 16) (.bound 17) (.bound 0)))))
  let α : Formula 1 25 := .conj model (.conj step master)
  let β : Formula 1 25 := .existsE (.conj (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 10)) (cmp_m (.bound 18) (.bound 17) (.bound 18) (.bound 4) .newest)))
  have hes : ∀ i, (es i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have hα : α.FreeClosed := by
    simp -implicitDefEqProofs [α, model, step, master, Definitional.Formula.FreeClosed, hes]
  have hβ : β.FreeClosed := by simp -implicitDefEqProofs [β, Definitional.Formula.FreeClosed]
  have fenv (M' : SetTheory.Structure.{u}) (hE : Extensional M') (η : Env M' 25) :
      Forces_d M' (η.bound 24) (η.bound 23) (η.bound 22) mstr_body_m
        ⟨fun i => (es i).eval η, η.free⟩ (η.bound 7) ↔
      Forces_d M' (η.bound 24) (η.bound 23) (η.bound 22) mstr_body_m
        (mstr_env_l (η.bound 20) (η.bound 19) (η.bound 5) (η.bound 6)) (η.bound 7) :=
    forces_env_l hE mstr_body_m mstr_body_closed_l _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))) _
  have raw (M' : SetTheory.Structure.{u}) (hN : M'.Models ZFC) (η : Env M' 25) :
      Formula.satisfies η α ↔
      let I' := kpair_interpretation_l M' hN.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hN)))
      (M'.IsOmega (η.bound 15) ∧ M'.IsRegularCardinal I' (η.bound 14) ∧ M'.mem (η.bound 15) (η.bound 14) ∧
        H_d I' (η.bound 14) (η.bound 13) ∧ Smem_d I' (η.bound 12) (η.bound 13) (η.bound 11) ∧
        Ssub_d I' (η.bound 12) (η.bound 10) (η.bound 13) (η.bound 11) (η.bound 9) (η.bound 8) ∧
        Selem_d I' (η.bound 15) (η.bound 12) (η.bound 10) ∧ M'.mem (η.bound 24) (η.bound 9) ∧
        M'.mem (η.bound 23) (η.bound 9) ∧ M'.mem (η.bound 22) (η.bound 9)) ∧
      (Two_step_d M' (η.bound 24) (η.bound 23) (η.bound 22) (η.bound 21) (η.bound 20) (η.bound 19)
          (η.bound 18) (η.bound 17) (η.bound 16) ∧
        Cond_order_d M' (η.bound 17) (η.bound 16) (η.bound 17) ∧ Name_d M' (η.bound 24) (η.bound 19) ∧
        M'.mem (η.bound 4) (η.bound 17) ∧ KPair_d M' (η.bound 4) (η.bound 7) (η.bound 6) ∧
        Below_d M' (η.bound 17) (η.bound 16) (η.bound 17) (η.bound 3) (η.bound 4) ∧
        KPair_d M' (η.bound 3) (η.bound 2) (η.bound 1)) ∧
      (Mstr_d M' (η.bound 24) (η.bound 23) (η.bound 22) (η.bound 9) (η.bound 7) ∧
        Ng_name_d M' (η.bound 24) (η.bound 9) (η.bound 5) ∧
        Forces_d M' (η.bound 24) (η.bound 23) (η.bound 22) mstr_body_m
          ⟨fun i => (es i).eval η, η.free⟩ (η.bound 7) ∧ M'.mem (η.bound 0) (η.bound 9) ∧
        Dense_set_d M' (η.bound 17) (η.bound 16) (η.bound 17) (η.bound 0)) := by
    let I' := kpair_interpretation_l M' hN.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hN)))
    simp only [α, model, step, master, Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff,
      Formula.satisfies_isRegularCardinal_iff I' hN.1, Formula.satisfies_mem_iff, h_sat_l I' hN.1,
      smem_sat_l I', ssub_sat_l I', selem_sat_l I' hN.1, two_step_sat_l hN.1,
      cond_order_sat_l hN.1, name_sat_l M' hN.1, kpair_sat_l M' hN.1, below_sat_l M' hN.1,
      mstr_sat_l M' hN.1, ng_name_sat_l M' hN.1, force_at_sat_l, dense_set_sat_l M' hN.1]
    rfl
  have result (M' : SetTheory.Structure.{u}) (hE : Extensional M') (η : Env M' 25) :
      Formula.satisfies η β ↔ ∃ x, M'.mem x (η.bound 0) ∧ M'.mem x (η.bound 9) ∧
        Cmp_d M' (η.bound 17) (η.bound 16) (η.bound 17) (η.bound 3) x := by
    simp only [β, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, cmp_sat_l M' hE]
    rfl
  apply (result M hZF.1 ρ).mp
  apply source_of_generics_theory_l (Γ := ZFC) α β hα hβ (.bound 24) (.bound 23) (.bound 22) (.bound 2)
    rfl rfl rfl rfl (fun M' hN hZ η O' hraw U hU hpU => ?_) hZF hZFC ρ O hpb.1 hpb.2.1
      ((raw M hZFC ρ).mpr ⟨⟨hω, hχ, hωχ, hH, ⟨hSub.source, hJ⟩, hSub, hElem, hB, hR, hz⟩,
        ⟨h, L, hT, hv, hvq, hr, hrp⟩, hm, hμ, (fenv M hZF.1 ρ).mpr hForce, hDN, hD⟩)
  obtain_dep ⟨⟨hω', hχ', hωχ', hH', hM', hSub', hElem', hB', hR', hz'⟩,
    ⟨h', L', hT', hv', hvq', hr', hrp'⟩, hm', hμ', hForce', hDN', hD'⟩ := (raw M' hZ η).mp hraw
  exact (result M' hN.1 η).mpr (two_step_master_hit_l O' hZ hU hω' hχ' hωχ' hH' hM'.2
    hSub' hElem' hB' hR' hz' h' L' hT' hv' hvq' hr' hrp' hm' hμ' ((fenv M' hN.1 η).mp hForce') hpU hDN' hD')

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Composition
