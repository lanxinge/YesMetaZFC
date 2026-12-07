import YesMetaZFC.SetTheory.Pmax.Closure.GenericHereditaryDecode
import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare

/-! # 原生坍塌值沿实际泛型末腿还原 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {N : Structure.{u}} {E : Structure.{v}}

/-- 已在泛型末腿值域中的任意带根关系码，其坍塌值也在同一条末腿的值域中。 -/
theorem Co_generic_root_d.hsmall_value_l (W : N.Models ZF) (Z : E.Models ZF)
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω Ω z q b : N.Domain} (hw : N.IsOmega ω) (ow : E.IsOmega (j ω)) (zero : ∀ t, ¬ N.mem t z)
    {G : N.Domain → Prop} {A T Q F H u Y : E.Domain} (P : Co_pmax_condition_d W ω Ω z q)
    (root : Co_generic_root_d W Z j G A P T Q F H u Y) (bD : N.mem b P.D)
    {B L η C D R r V f x : E.Domain} (bu : Rd_entry_d (j b) B u)
    (sq : Oc_square_d (j Ω) L η C) (read : Cl_hread_d (j Ω) (j z) L C B D R r)
    (iso : Wc_iso_d D R V f) (rx : Rd_entry_d r x f) (tc : Tc_d x V) :
    ∃ a : (smdl_structure_l (kp_pair_l (ZF.modelsKP W)) (R := P.R) P.src.1.2.1).Domain,
      Cl_hsmall_d P.kpD P.k a ∧ Rd_entry_d (j a.val) x u := by
  let K := ZF.modelsKP W
  let J := ZF.modelsKP Z
  let I := kp_pair_l J
  let S₀ := smdl_structure_l (kp_pair_l K) (R := P.R) P.src.1.2.1
  obtain_dep ⟨_,_,_,_,d,S,_,_,_,_,tr,dst,cone,_,zu,ku,_,_,_⟩ := root.terminal
  let src := image_smem_l j ji jf K J P.src
  let S₁ := smdl_structure_l I (R := j P.R) src.1.2.1
  let S₂ := smdl_structure_l I (R := S) dst.1.2.1
  have fm := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have tr₁ := image_transitive_l j jf P.transitive
  have kp₁ := image_smdl_models_l j ji jf K J P.src.1 P.kpD
  have core₁ := image_smdl_models_l j ji jf K J P.src.1 P.circle.core
  have kp₂ := fm.native_models_l Z ow src.1 dst.1 kp₁
  have core₂ := fm.native_models_l Z ow src.1 dst.1 core₁
  have mem {a b : N.Domain} := image_member_l j ji jf (a := a) (b := b)
  obtain_dep ⟨o,empty,ow₀⟩ := hw.1.1
  have oz : o = z := W.1.eq_of_same_members o z (fun a => iff_of_false (empty a) (zero a))
  have wD : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have zD := P.transitive ω wD z (oz ▸ ow₀)
  have jzD := mem.mpr zD
  have zeroE (t : E.Domain) : ¬ E.mem t (j z) := fun tz =>
    ((jf z t).mp tz).elim (fun a ha => zero a ha.1)
  obtain_dep ⟨z',z'Y,zz'⟩ := fm.1.1.2.2 (j z) jzD
  let φ₀ : Formula 1 1 := Formula.forallMem .newest .falsum
  let ρ₀ (a : E.Domain) : Env E 1 := ⟨fun _ => a,fun _ => a⟩
  have emptyAt a : Formula.satisfies (ρ₀ a) φ₀ ↔ ∀ t, ¬ E.mem t a := by
    simp only [ρ₀,φ₀,Formula.satisfies_forallMem_iff,Formula.satisfies_falsum_iff]
    rfl
  have e' := (emptyAt z').mp ((smap_delta_l I Z ow tr₁ tr src dst fm φ₀
    (by simp -implicitDefEqProofs [φ₀,Definitional.Formula.FreeClosed]) (.forallMem _ .falsum)
    (ρ₀ (j z)) (ρ₀ z') (fun _ => zz')).mp ((emptyAt (j z)).mpr zeroE))
  have eq := Z.1.eq_of_same_members z' (j z) (fun t => iff_of_false (e' t) (zeroE t))
  subst z'
  let κ₁ : S₁.Domain := ⟨j P.k.val,mem.mpr P.k.property⟩
  let z₁ : S₁.Domain := ⟨j z,jzD⟩
  let b₁ : S₁.Domain := ⟨j b,mem.mpr bD⟩
  let κ₂ : S₂.Domain := ⟨j Ω,fm.1.1.output_mem_of_pairMember ku⟩
  let z₂ : S₂.Domain := ⟨j z,z'Y⟩
  let b₂ : S₂.Domain := ⟨B,fm.1.1.output_mem_of_pairMember bu⟩
  have oκ₂ : S₂.IsOrdinal κ₂ := by
    let τ : Env S₂ 1 := ⟨fun _ => κ₂,fun _ => κ₂⟩
    exact (KP.ord0_sat_l kp₂ τ .newest).mp ((smem_delta_image_l I dst tr (KP.ord0_delta_l .newest) τ).mpr
      ((KP.ord0_sat_l J (image_env_l (M := S₂) (N := E) Subtype.val τ) .newest).mpr sq.1))
  let e₂ : S₂.Domain → E.Domain := Subtype.val
  have ei₂ : Function.Injective e₂ := fun _ _ h => Subtype.ext h
  have ef₂ := smem_full_l I dst tr
  obtain_dep ⟨a₂,_,value₂,small₂⟩ := cl_hsmall_decode_l Z kp₂ e₂ ei₂ ef₂ (Co_zf_core_d.separates_l core₂)
    (z := z₂) (B := b₂) oκ₂ sq read iso rx tc
  let ρ : Env S₁ 3 := ⟨fun i => [κ₁,z₁,b₁].get i,fun _ => z₁⟩
  let σ : Env S₂ 3 := ⟨fun i => [κ₂,z₂,b₂].get i,fun _ => z₂⟩
  let φ : Formula 1 4 := .conj (cl_hvalue_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (cl_hsmall_m (.bound 1) .newest)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  have test₁ a : Formula.satisfies (ρ.push a) φ ↔ Cl_hvalue_d κ₁ z₁ b₁ a ∧ Cl_hsmall_d kp₁ κ₁ a :=
    (Formula.satisfies_conj_iff ..).trans (and_congr
      (cl_hvalue_sat_l kp₁ (ρ.push a) (.bound 1) (.bound 2) (.bound 3) .newest)
      (cl_hsmall_sat_l kp₁ (ρ.push a) (.bound 1) .newest))
  have test₂ a : Formula.satisfies (σ.push a) φ ↔ Cl_hvalue_d κ₂ z₂ b₂ a ∧ Cl_hsmall_d kp₂ κ₂ a :=
    (Formula.satisfies_conj_iff ..).trans (and_congr
      (cl_hvalue_sat_l kp₂ (σ.push a) (.bound 1) (.bound 2) (.bound 3) .newest)
      (cl_hsmall_sat_l kp₂ (σ.push a) (.bound 1) .newest))
  have params : ∀ i : Fin 3, Rd_entry_d (ρ.bound i).val (σ.bound i).val u :=
    Fin.cases ku (Fin.cases zz' (Fin.cases bu (fun i => i.elim0)))
  have exists₁ := (smap_source_l I Z ow src.1 dst.1 fm (.existsE φ) closed ρ σ params).mpr
    ((Formula.satisfies_exists_iff ..).mpr ⟨a₂,(test₂ a₂).mpr ⟨value₂,small₂⟩⟩)
  obtain ⟨a₁,ha⟩ := (Formula.satisfies_exists_iff ..).mp exists₁
  obtain_dep ⟨y,yY,ay⟩ := fm.1.1.2.2 a₁.val a₁.property
  let a₂' : S₂.Domain := ⟨y,yY⟩
  have moved := (smap_source_l I Z ow src.1 dst.1 fm φ closed (ρ.push a₁) (σ.push a₂')
    (Fin.cases ay params)).mp ha
  have valueY := cl_hvalue_image_l Z kp₂ e₂ ei₂ ef₂ ((test₂ a₂').mp moved).1
  have valueX : Cl_hvalue_d (j Ω) (j z) B x := ⟨L,η,C,D,R,r,V,f,sq,read,iso,rx⟩
  have eq : y = x := cl_hvalue_unique_l Z valueY valueX
  obtain_dep ⟨g,_,onto,values,rel⟩ := image_smdl_iso_l j ji jf K J P.src.1
  obtain_dep ⟨a,ga⟩ := onto a₁
  have gk : g P.k = κ₁ := Subtype.ext (values P.k)
  let θ : Env S₀ 2 := ⟨Fin.cases a (fun _ => P.k),fun _ => a⟩
  have small₁ := (cl_hsmall_sat_l kp₁ (image_env_l g θ) (.bound 1) .newest).mpr
    (show Cl_hsmall_d kp₁ (g P.k) (g a) from gk.symm ▸ ga.symm ▸ ((test₁ a₁).mp ha).2)
  have small := (formula_image_l g onto rel (cl_hsmall_m (.bound 1) .newest) θ).mpr small₁
  have ea : j a.val = a₁.val := (values a).symm.trans (congrArg Subtype.val ga)
  exact ⟨a,(cl_hsmall_sat_l P.kpD θ (.bound 1) .newest).mp small,ea.symm ▸ eq ▸ ay⟩

end YesMetaZFC.SetTheory.Pmax
