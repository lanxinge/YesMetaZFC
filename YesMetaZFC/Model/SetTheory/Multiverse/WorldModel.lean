import YesMetaZFC.Model.SetTheory.Multiverse.Ambient
import YesMetaZFC.Model.SetTheory.Multiverse.NativeTransport
import YesMetaZFC.Model.SetTheory.Multiverse.SaturatedModels
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax

/-! # 良基背景中的 ZFC 模型码

良基背景内的每个公式程序可以还原为原公式。把赋值图中要更新的槽位绑定为
分离与收集模式的变元，即可从外部模型性构造完整的内部模型证书。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics Model.SmallGraph
universe u
variable {B : Mv_bg_m.{u}}

private theorem gh_row_values_l (M : B.world_m) {n : Nat} (v : Fin n → B.model.Domain)
    (hv : ∀ i, B.model.mem (v i) B.omega) {f : B.model.Domain}
    (hf : B.model.IsSetFunctionFromTo B.pair_l f B.omega M.carrier) :
    ∃ a : Fin n → M.native_l.Domain, ∀ i, B.model.PairMember B.pair_l (v i) (a i).val f := by
  have value i : ∃ x : M.native_l.Domain, B.model.PairMember B.pair_l (v i) x.val f := by
    obtain_dep ⟨x,hx,h⟩ := hf.2.2 _ (hv i)
    exact ⟨⟨x,hx⟩,h⟩
  exact Classical.axiomOfChoice value

theorem gh_rf_ext_l (M : B.world_m) (h : Extensional M.native_l) : Rf_ext_d B.pair_l M.carrier M.rel := by
  intro x hx y hy same
  exact congrArg Subtype.val (h.eq_of_same_members (⟨x,hx⟩ : M.native_l.Domain) ⟨y,hy⟩
    (fun z => same z.val z.property))

theorem gh_zfc_wf_l (wf : WellFounded B.model.mem) (M : B.world_m) (Z : M.native_l.Models ZFC) :
    M.zfc_d B.omega := by
  classical
  let I := B.pair_l
  let E := B.zf.1
  let S := ZFC.models_zf_l Z
  have ext := gh_rf_ext_l M Z.1
  refine ⟨M.spec,ext,?_,⟨?_,?_⟩⟩
  · rintro ⟨a,f⟩
    have read (φ : Sentence) (hp : ZFC φ) : Formula.satisfies ⟨a,f⟩ φ.formula := by
      have eq : a = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [eq]
      exact (SetTheory.Structure.satisfiesSentence_iff M.native_l φ).mp (Z.2 φ hp) f
    simp only [zc_base_m, Formula.satisfies_conj_iff]
    exact_pack ⟨read _ (.zf .extensionality),read _ (.zf .emptySet),read _ (.zf .pairing),
      read _ (.zf .union),read _ (.zf .powerSet),read _ (.zf .infinity),
      read _ (.zf .foundation),read _ .choice⟩
  · intro D F n r i f A hD hF hr hi hf hA
    obtain_dep ⟨k,v,φ,_,hv,hφ,sem⟩ := sfm_decompile_l B.zf wf B.natural hF hr
    obtain_dep ⟨a,ha⟩ := gh_row_values_l M v hv ((hD f).mp hf)
    let ρ : Env M.native_l k := ⟨a,fun _ => ⟨A,hA⟩⟩
    let t (j : Fin k) : Term (k+1) := if v j = i then .newest else .bound j.succ
    let ψ := φ.bind t
    have closed : ψ.FreeClosed :=
      (Definitional.Formula.freeClosed_bind_iff_of_closed t
        (fun j => by
          by_cases h : v j = i
          · rw [show t j = .newest from ite_eq_left h]
            rfl
          · rw [show t j = .bound j.succ from ite_eq_right h]
            rfl) φ).mpr hφ
    let D' : UnarySchema k := {code := closedₛ[closed] ψ}
    have read (x : M.native_l.Domain) (g : B.model.Domain) (up : Senv_update_d I f i x.val g) :
        Ssat_d I M.carrier M.rel D F n r g ↔ D'.denote ρ x := by
      let τ := ρ.push x
      have hg := (hD g).mpr (up.function_l I ((hD f).mp hf) hi x.property)
      have at_j j : B.model.PairMember I (v j) ((t j).eval τ).val g := by
        by_cases eq : v j = i
        · rw [show t j = .newest from ite_eq_left eq]
          exact (up.2 (v j) x.val).mpr (.inl ⟨eq,rfl⟩)
        · rw [show t j = .bound j.succ from ite_eq_right eq]
          exact (up.2 (v j) (a j).val).mpr (.inr ⟨eq,ha j⟩)
      have v' := sem M.carrier M.rel D M.code g M.spec ext hD hg
        (Definitional.Env.substitute τ t) at_j
      exact v'.trans ((UnarySchema.read_open ψ closed ρ x).trans (Formula.satisfies_bind τ t φ)).symm
    obtain_dep ⟨C, hc⟩ := ZF.separation_exists_d S D' ρ ⟨A,hA⟩
    refine ⟨C.val,C.property,fun x hx => (hc ⟨x,hx⟩).trans (and_congr_right fun _ => ?_)⟩
    refine ⟨fun ht => ?_,fun ⟨g,u,ht⟩ => (read ⟨x,hx⟩ g u).mp ht⟩
    obtain_dep ⟨g,u,_⟩ := senv_update_exists_l I B.zf ((hD f).mp hf) hi hx
    exact ⟨g,u,(read ⟨x,hx⟩ g u).mpr ht⟩
  · intro D F n r i j f A hD hF hr hi hj ne hf hA total
    obtain_dep ⟨k,v,φ,_,hv,hφ,sem⟩ := sfm_decompile_l B.zf wf B.natural hF hr
    obtain_dep ⟨a,ha⟩ := gh_row_values_l M v hv ((hD f).mp hf)
    let ρ : Env M.native_l k := ⟨a,fun _ => ⟨A,hA⟩⟩
    let t (l : Fin k) : Term (k+2) :=
      if v l = i then .bound 1 else if v l = j then .newest else .bound l.succ.succ
    let ψ := φ.bind t
    have closed : ψ.FreeClosed :=
      (Definitional.Formula.freeClosed_bind_iff_of_closed t
        (fun l => by
          by_cases h : v l = i
          · rw [show t l = .bound 1 from ite_eq_left h]
            rfl
          · by_cases h' : v l = j
            · rw [show t l = .newest by simp only [t,ite_eq_right h,ite_eq_left h']]
              rfl
            · rw [show t l = .bound l.succ.succ by simp only [t,ite_eq_right h,ite_eq_right h']]
              rfl) φ).mpr hφ
    let D' : BinarySchema k := {code := closedₛ[closed] ψ}
    have read (x y : M.native_l.Domain) :
        Sbin_d I M.carrier M.rel D F n r i j f x.val y.val ↔ D'.denote ρ x y := by
      obtain_dep ⟨g,ug,fg⟩ := senv_update_exists_l I B.zf ((hD f).mp hf) hi x.property
      obtain_dep ⟨h,uh,fh⟩ := senv_update_exists_l I B.zf fg hj y.property
      let τ := (ρ.push x).push y
      have at_l l : B.model.PairMember I (v l) ((t l).eval τ).val h := by
        by_cases eq : v l = i
        · have dif : v l ≠ j := eq ▸ ne
          have hx := (ug.2 (v l) x.val).mpr (.inl ⟨eq,rfl⟩)
          rw [show t l = .bound 1 from ite_eq_left eq]
          exact (uh.2 (v l) x.val).mpr (.inr ⟨dif,hx⟩)
        · by_cases eq' : v l = j
          · rw [show t l = .newest by simp only [t,ite_eq_right eq,ite_eq_left eq']]
            exact (uh.2 (v l) y.val).mpr (.inl ⟨eq',rfl⟩)
          · rw [show t l = .bound l.succ.succ by simp only [t,ite_eq_right eq,ite_eq_right eq']]
            exact (uh.2 (v l) (a l).val).mpr (.inr ⟨eq',(ug.2 _ _).mpr (.inr ⟨eq,ha l⟩)⟩)
      have v' := sem M.carrier M.rel D M.code h M.spec ext hD ((hD h).mpr fh)
        (Definitional.Env.substitute τ t) at_l
      exact (sbin_value_l I E ug uh).trans (v'.trans
        ((BinarySchema.read_open ψ closed ρ x y).trans (Formula.satisfies_bind τ t φ)).symm)
    obtain ⟨C,hC⟩ := ZF.collection_exists_d S D' ρ ⟨A,hA⟩ (fun x hx => by
      obtain_dep ⟨y,hy,h⟩ := total x.val x.property hx
      exact ⟨⟨y,hy⟩,(read x ⟨y,hy⟩).mp h⟩)
    refine ⟨C.val,C.property,fun x hx ha => ?_⟩
    obtain_dep ⟨y,hy,ht⟩ := hC ⟨x,hx⟩ ha
    exact ⟨y.val,y.property,hy,(read ⟨x,hx⟩ y).mpr ht⟩

/-- 家族以实际集合码标记。在良基小图背景中，内部证书与外部 ZFC 模型性
    由 `gh_zfc_wf_l` 和 `Mv_bg_m.models_l` 双向对应。 -/
noncomputable def Gh_family_d (B : Mv_bg_m.{u}) (c : B.model.Domain) : Prop :=
  ∃ M : B.world_m, M.code = c ∧ M.zfc_d B.omega ∧ Mv_saturated_d (model_l M.native_l) ∧
    ∃ e : Nat → M.native_l.Domain, Function.Surjective e

theorem gh_family_code_l (M : B.world_m) (h : Gh_family_d B M.code) :
    M.zfc_d B.omega ∧ Mv_saturated_d (model_l M.native_l) ∧
      ∃ e : Nat → M.native_l.Domain, Function.Surjective e := by
  obtain_dep ⟨⟨c,X,R,hm⟩,h,z,s,n⟩ := h
  cases M with
  | mk d Y S hk =>
    change c = d at h
    subst d
    obtain ⟨rfl,rfl⟩ := smdl_unique_l B.pair_l hm hk
    exact ⟨z,s,n⟩

theorem gh_family_inhabited_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (h : Consistent ZFC) : ∃ c, Gh_family_d (gh_sg_m hw) c := by
  obtain_dep ⟨M,Z,S,N⟩ := gh_ccsm_exists_l (fo_theory ZFC) h
  obtain_dep ⟨K,e,i,o,m,_⟩ := gh_sg_encode_l hw (reduct M) N
  have ZK := gh_mem_models_l e o m (gh_reduct_zfc_l M Z)
  have SK := gh_mem_sat_l e i o m (gh_reduct_sat_l M S)
  obtain_dep ⟨f,hf⟩ := N
  exact_pack ⟨K.code,K,rfl,gh_zfc_wf_l SG_set.mem_wf K ZK,SK,e ∘ f,fun x => by
    obtain ⟨y,rfl⟩ := o x
    obtain ⟨n,rfl⟩ := hf y
    exact ⟨n,rfl⟩⟩

end YesMetaZFC.SetTheory.Multiverse
