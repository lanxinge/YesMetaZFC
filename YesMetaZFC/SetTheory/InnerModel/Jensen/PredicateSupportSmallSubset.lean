import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeOrdinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 向下延拓对小序数子集的回收

原低层中的集合有有限序数名字。搬运有界的核验证书，再沿扩张图回拉名字。
当集合是低序数的子集时，扩张图已在每一个可能成员上与原图一致，
外延性因而识别回拉后的集合本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 回拉图只需已延拓低序数和取到有限支持，即可延拓低层的有界序数子集。 -/
theorem Spred_s1map_d.small_subset_l (Z : M.Models ZF)
    {ω A₀ β₀ B₀ ρ₀ c₀ R₀ A α C c R A' Y e R' j g ξ D x : M.Domain}
    (hw : M.IsOmega ω) (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (trY : M.TransitiveSet Y)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ A₀ R₀)
    (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (s' : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A' R')
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ c R j s₀.1 s.1)
    (h : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e R' c R g s'.1 s.1)
    (support : ∀ {P P'}, Rd_entry_d P P' j → Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P →
      M.MemberSubset P ρ₀ → ∃ y, Rd_entry_d y P' g)
    (ord : ∀ {a a'}, M.mem a ρ₀ → Rd_entry_d a a' j → Rd_entry_d a a' g)
    (lt : M.mem ξ ρ₀) (dx : Rd_entry_d D x j) (sub : M.MemberSubset D ξ) : Rd_entry_d D x g := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tx := ja_value_trans_l K h₀
  have ty := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  have dB := f.inject.1.input_mem_of_pairMember dx
  obtain_dep ⟨p,pB,fin,op,T,tB,W,wB,name⟩ := ra_si_name_cover_l Z hw ob₀ h₀ dB
  obtain_dep ⟨p',p'C,pp⟩ := f.inject.1.2.2 p pB
  obtain_dep ⟨T',t'C,tt⟩ := f.inject.1.2.2 T tB
  obtain_dep ⟨W',w'C,ww⟩ := f.inject.1.2.2 W wB
  have name' := (f.si_name_l Z s₀ s tx ty (ja_value_closed_l K ob₀ h₀) tt ww pp dx).mp name
  obtain_dep ⟨v,vp⟩ := support pp fin (fun a ha => (ht₀ a).mpr ⟨tx p pB a ha,op a ha⟩)
  let v₀ : {a // M.mem a Y} := ⟨v,h.inject.1.input_mem_of_pairMember vp⟩
  let v₁ : {a // M.mem a C} := ⟨p',p'C⟩
  let η : Env (smdl_structure_l I (R := R') s'.1.2.1) 1 := ⟨fun _ => v₀, fun _ => v₀⟩
  let θ : Env (smdl_structure_l I (R := R) s.1.2.1) 1 := ⟨fun _ => v₁, fun _ => v₁⟩
  let x₁ : {a // M.mem a C} := ⟨x,f.inject.1.output_mem_of_pairMember dx⟩
  have query : Formula.satisfies (θ.push x₁) pr_si_name_m :=
    (pr_si_name_sat_l I Z s ty cl _).mpr ⟨T',t'C,W',w'C,name'⟩
  have ex := h.source (.existsE pr_si_name_m) pr_si_name_closed_l (.existsE pr_si_name_sigma1_l) η θ (fun _ => vp)
  rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff] at ex
  obtain_dep ⟨y,hy⟩ := ex.mpr ⟨x₁,query⟩
  obtain_dep ⟨z,zC,yz⟩ := h.inject.1.2.2 y.val y.property
  let z₁ : {a // M.mem a C} := ⟨z,zC⟩
  have hz := (h.source pr_si_name_m pr_si_name_closed_l pr_si_name_sigma1_l (η.push y) (θ.push z₁)
    (Fin.cases yz (fun _ => vp))).mp hy
  obtain_dep ⟨U,_,V,_,nameZ⟩ := (pr_si_name_sat_l I Z s ty cl (θ.push z₁)).mp hz
  have eq := ra_si_name_unique_l Z hw nameZ name'
  have yx : Rd_entry_d y.val x g := eq ▸ yz
  have ⟨ξB,oξ⟩ := (ht₀ ξ).mp lt
  obtain_dep ⟨ξ',_,ξξ⟩ := f.inject.1.2.2 ξ ξB
  have sg := h.s0_l I
  have yξ := (sg.subset_l I k s' s trY ty yx (ord lt ξξ)).mpr ((f.subset_l I k s₀ s tx ty dx ξξ).mp sub)
  have same : y.val = D := Z.1.eq_of_same_members y.val D fun a => by
    have test (aξ : M.mem a ξ) : M.mem a y.val ↔ M.mem a D := by
      have aB := tx ξ ξB a aξ
      obtain_dep ⟨a',_,aa⟩ := f.inject.1.2.2 a aB
      have low := (ht₀ a).mpr ⟨aB,oξ.mem aξ⟩
      exact (sg.mem_l k s' s (ord low aa) yx).trans (f.mem_l k s₀ s aa dx).symm
    exact ⟨fun ha => (test (yξ a ha)).mp ha, fun ha => (test (sub a ha)).mpr ha⟩
  exact same ▸ yx

/-- 共尾有界初等图可把目标中的列截面反射回源层。 -/
theorem Ra_column_amen_d.pullback_l (k : M.Models KP) {X Y P Q ρ σ c R d S j : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X P R) (sy : Spred_d (kp_pair_l k) d Y Q S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (hx : Ra_height_d ρ X) (hy : Ra_height_d σ Y)
    (cof : ∀ v, M.mem v Y → ∃ a b, Rd_entry_d a b j ∧ M.mem v b)
    (amen : Ra_column_amen_d Y Q σ) : Ra_column_amen_d X P ρ := by
  let I := kp_pair_l k
  intro ξ hξ t ht U W pair prod V cut
  have ⟨ξX,oξ⟩ := (hx ξ).mp hξ
  have uX := cl .pair t t t ht ht ht U pair
  have wX := cl .prod ξ U ξ ξX uX ξX W prod
  obtain_dep ⟨ξ',ξ'Y,ξξ⟩ := f.inject.1.2.2 ξ ξX
  obtain_dep ⟨t',t'Y,tt⟩ := f.inject.1.2.2 t ht
  obtain_dep ⟨U',_,uu⟩ := f.inject.1.2.2 U uX
  obtain_dep ⟨W',w'Y,ww⟩ := f.inject.1.2.2 W wX
  have lt := (hy ξ').mpr ⟨ξ'Y,(f.ordinal_l k sx sy tx ty ξξ).mp oξ⟩
  obtain_dep ⟨D,hd⟩ := ra_cut_exists_l k Q W'
  have dY := amen ξ' lt t' t'Y U' W'
    ((f.rud_l I k sx sy tx ty .pair tt tt tt uu).mp pair)
    ((f.rud_l I k sx sy tx ty .prod ξξ uu ξξ ww).mp prod) D hd
  obtain_dep ⟨a,b,ab,db⟩ := cof D dY
  let η : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨a,f.inject.1.input_mem_of_pairMember ab⟩ (fun _ => ⟨W,wX⟩), fun _ => ⟨W,wX⟩⟩
  let θ : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨b,f.inject.1.output_mem_of_pairMember ab⟩ (fun _ => ⟨W',w'Y⟩), fun _ => ⟨W',w'Y⟩⟩
  let φ : Formula 1 2 := pr_some_m .newest (pr_cut_m (.bound 2) .newest)
  have read {X A R c} (s : Spred_d I c X A R) (tr : M.TransitiveSet X)
      (ρ : Env (smdl_structure_l I (R := R) s.1.2.1) 2) :
      Formula.satisfies ρ φ ↔ ∃ x : {v // M.mem v X}, M.mem x.val (ρ.bound 0).val ∧ Ra_cut_d A (ρ.bound 1).val x.val := by
    simp only [φ,pr_some_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pr_mem_sat_l I k s,pr_cut_term_sat_l I k s tr]
    rfl
  have test := f.source φ ⟨pr_mem_closed_l _ _ rfl rfl,pr_cut_closed_l _ _ rfl rfl⟩
    (.some _ (.cut ..)) η θ (Fin.cases ab (fun _ => ww))
  obtain_dep ⟨x,_,hc⟩ := (read sx tx η).mp (test.mpr ((read sy ty θ).mpr ⟨⟨D,dY⟩,db,hd⟩))
  exact ra_cut_unique_l k.1 hc cut ▸ x.property

end YesMetaZFC.SetTheory.InnerModel
