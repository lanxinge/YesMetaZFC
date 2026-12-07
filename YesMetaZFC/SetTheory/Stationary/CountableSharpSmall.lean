import YesMetaZFC.SetTheory.Stationary.CountableSharpGround

/-! # 对称实数并与原乘积顶条件的共同扩张比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原全乘积的顶条件真值等价于实际泛型中同一短层公式的真值。
    比较只读指定参数的检查名和对称实数并的值。 -/
theorem cr_top_query_l (Z₀ : M.Models ZF) {ω η B T W σ δ r : M.Domain} (hw : M.IsOmega ω)
    (heights : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z₀)) η ω W)
    (product : Fp_product_d Z₀ ω η B T) (name : Rp_name_d Z₀ ω η B σ)
    {G : M.Domain → Prop} (gen : Generic_d M B T B G)
    (k : M.Domain → (extension_l M Z₀ B T B G).Domain)
    (kg : ∀ a, Gval_d M B T B G a (k a))
    {A : (extension_l M Z₀ B T B G).Domain} (value : Qval_d M B T B G σ A) :
    Cr_top_d ω δ B T σ r ↔
      Cr_sharp_d (preserves_zf_l (product.order_l Z₀) Z₀ gen) (k ω) A (k δ) (k r) := by
  let O := product.order_l Z₀
  let z := preserves_zf_l O Z₀ gen
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨ho,top⟩ := product.empty_top_l Z₀ hw empty
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have go := gen.upward p o hp ho (top p (gen.proper p hp).1)
  obtain_dep ⟨i,check,_,_⟩ := check_map_l O Z₀ gen go
  have eq : i = k := funext fun a => (gval_check_map_l O Z₀ gen go i check a (k a)).mp (kg a)
  subst i
  have read {s t u} (cs : Check_d M o ω s) (ct : Check_d M o δ t) (cu : Check_d M o r u) :
      Forces_d M B T B (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩ : Env M 4) o ↔
      Cr_sharp_d z (k ω) A (k δ) (k r) := by
    let ρ : Env M 4 := ⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩
    let ξ : Env _ 4 := ⟨fun i => [k ω,A,k δ,k r].get i,fun _ => A⟩
    let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
    have params : ∀ i, ρ.bound i = σ ∨ ∃ x, Check_d M o x (ρ.bound i) :=
      Fin.cases (Or.inr ⟨ω,cs⟩) (Fin.cases (Or.inl rfl)
        (Fin.cases (Or.inr ⟨δ,ct⟩) (Fin.cases (Or.inr ⟨r,cu⟩) (fun i => Fin.elim0 i))))
    have values : ∀ i, Qval_d M B T B G (ρ.bound i) (ξ.bound i) :=
      Fin.cases (check ω _ cs) (Fin.cases value (Fin.cases (check δ _ ct) (Fin.cases (check r _ cu) (fun i => Fin.elim0 i))))
    exact (name.top_truth_l Z₀ hw heights.1 product empty gen φ
      (cr_sharp_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ params ξ values).trans (cr_sharp_sat_l z ξ ..)
  constructor
  · rintro ⟨e,s,t,u,ee,cs,ct,cu,h⟩
    have eq := Z₀.1.eq_of_same_members e o (fun x => iff_of_false (ee x) (empty x))
    subst e
    exact (read cs ct cu).mp h
  · intro h
    obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M Z₀ ho ω
    obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M Z₀ ho δ
    obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M Z₀ ho r
    exact_pack ⟨o,s,t,u,empty,cs,ct,cu,(read cs ct cu).mpr h⟩

variable (zC : M.Models ZFC)

/-- 两个合格高度从同一实际对称实数并读取同一测度蓝图。
    顶条件的等价逐码成立，包括不在任务域里的码。 -/
theorem cr_top_height_l {ω η P R W σ ρ κ δ₀ δ₁ : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (heights : M.IsSetFunctionFromTo I η ω W) (product : Fp_product_d Z ω η P R)
    (name : Rp_name_d Z ω η P σ) (hρκ : M.mem ρ κ)
    (bound : ∀ i a, Entry_d M i a η → M.MemberSubset a ρ) (meas : Measurable_d I κ)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
    (k : M.Domain → (extension_l M Z P R P G).Domain) (ki : Function.Injective k)
    (kf : ∀ a x, (extension_l M Z P R P G).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (kg : ∀ a, Gval_d M P R P G a (k a)) :
    let E := extension_l M Z P R P G
    let z := preserves_zf_l (product.order_l Z) Z gen
    let I' := kp_pair_l (ZF.modelsKP z)
    ∀ {A μ : E.Domain}, Qval_d M P R P G σ A → E.CardinalLessOrEqual I' A μ →
      (∀ δ, δ = δ₀ ∨ δ = δ₁ →
        E.mem (k δ) (k κ) ∧ E.mem (k ω) (k δ) ∧ E.IsRegularCardinal I' (k δ) ∧ E.mem μ (k δ)) →
      ∀ x, Cr_top_d ω δ₀ P R σ x ↔ Cr_top_d ω δ₁ P R σ x := by
  dsimp only
  intro A μ value small levels
  let E := extension_l M Z P R P G
  let z := preserves_zf_l (product.order_l Z) Z gen
  have oκ := image_ordinal_l k ki kf Z.1 (internal_foundation_l (product.order_l Z) Z gen) meas.1.1
  obtain_dep ⟨h₀,a₀,r₀,b₀⟩ := levels δ₀ (Or.inl rfl)
  obtain_dep ⟨h₁,a₁,r₁,b₁⟩ := levels δ₁ (Or.inr rfl)
  obtain_dep ⟨D,_,family⟩ := cr_symmetric_sharp_family_l zC name hw std heights product gen k ki kf kg hρκ
    bound meas value (oκ.transitive _ h₀ _ b₀) small
  have atHeight {δ} (h : E.mem (k δ) (k κ)) (a : E.mem (k ω) (k δ))
      (r : E.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) (k δ)) (b : E.mem μ (k δ)) :
      ∀ x, Cr_top_d ω δ P R σ x ↔ E.mem (k x) D :=
    fun x => (cr_top_query_l Z hw heights product name gen k kg value).trans
      ((family _ h a r b).read_l z r (k x))
  exact fun x => (atHeight h₀ a₀ r₀ b₀ x).trans (atHeight h₁ a₁ r₁ b₁ x).symm

section
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
local_alias "IM" => kp_pair_l (ZF.modelsKP ZM)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

/-- 共同全扩张识别对称实数并，顶条件的比较直接传递同一短层公式。 -/
theorem cr_top_agree_l
    {ω η B T W σ δ r : M.Domain} {ω' η' B' T' W' σ' δ' r' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega ω')
    (heights : M.IsSetFunctionFromTo IM η ω W) (heights' : N.IsSetFunctionFromTo IN η' ω' W')
    (p : Fp_product_d ZM ω η B T) (p' : Fp_product_d ZN ω' η' B' T')
    (n : Rp_name_d ZM ω η B σ) (n' : Rp_name_d ZN ω' η' B' σ')
    {G : M.Domain → Prop} {G' : N.Domain → Prop}
    (g : Generic_d M B T B G) (g' : Generic_d N B' T' B' G')
    (k : M.Domain → (extension_l M ZM B T B G).Domain)
    (k' : N.Domain → (extension_l N ZN B' T' B' G').Domain)
    (kg : ∀ a, Gval_d M B T B G a (k a)) (kg' : ∀ a, Gval_d N B' T' B' G' a (k' a))
    (f : (extension_l M ZM B T B G).Domain → (extension_l N ZN B' T' B' G').Domain)
    (fi : Function.Injective f) (fo : Function.Surjective f)
    (full : ∀ a y, (extension_l N ZN B' T' B' G').mem y (f a) ↔
      ∃ x, (extension_l M ZM B T B G).mem x a ∧ f x = y)
    (fw : f (k ω) = k' ω') (fd : f (k δ) = k' δ')
    (fr : f (k r) = k' r')
    (real : ∀ y, Rp_value_d ZN ω' η' B' T' G' y ↔
      ∃ x, Rp_value_d ZM ω η B T G x ∧ f x = y) :
    Cr_top_d ω δ B T σ r ↔ Cr_top_d ω' δ' B' T' σ' r' := by
  let Y := extension_l N ZN B' T' B' G'
  let X := extension_l M ZM B T B G
  let zX := preserves_zf_l (p.order_l ZM) ZM g
  let zY := preserves_zf_l (p'.order_l ZN) ZN g'
  obtain_dep ⟨A,av,rp⟩ := n.value_l ZM hw heights p g
  obtain_dep ⟨A',av',rp'⟩ := n'.value_l ZN hw' heights' p' g'
  have sameA : f A = A' := zY.1.eq_of_same_members _ _ fun y =>
    (full A y).trans ((exists_congr fun x => and_congr_left fun _ => rp x).trans
      ((real y).symm.trans (rp' y).symm))
  let ξ : Env X 4 := ⟨fun i => [k ω,A,k δ,k r].get i,fun _ => A⟩
  let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have lift := formula_image_l f fo (fun a b => (image_member_l f fi full (a := a) (b := b)).symm) φ ξ
  have core : Cr_sharp_d zX (k ω) A (k δ) (k r) ↔ Cr_sharp_d zY (k' ω') A' (k' δ') (k' r') := by
    have hs : Formula.satisfies ξ φ ↔ Cr_sharp_d zX (k ω) A (k δ) (k r) := cr_sharp_sat_l zX ξ ..
    have ht : Formula.satisfies (image_env_l f ξ) φ ↔ Cr_sharp_d zY (f (k ω)) (f A) (f (k δ)) (f (k r)) :=
      cr_sharp_sat_l zY (image_env_l f ξ) ..
    rw [fw,fd,fr,sameA] at ht
    exact hs.symm.trans (lift.trans ht)
  exact (cr_top_query_l ZM hw heights p n g k kg av).trans
    (core.trans (cr_top_query_l ZN hw' heights' p' n' g' k' kg' av').symm)

end

end YesMetaZFC.SetTheory.Stationary
