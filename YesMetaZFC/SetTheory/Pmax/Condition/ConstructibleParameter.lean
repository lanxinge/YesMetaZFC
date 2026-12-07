import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedCritical

/-! # 条件参数的相对可构造性与第一不可数序数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 对序数子集和二值实数使用传递种子：加入两个参数及其序数界。 -/
set_predicate Co_parameter_seed0_d / co_parameter_seed0_m (κ a x S) in M using (Extensional M) :=
  ⟪κ ∈ S ∧ a ∈ S ∧ x ∈ S ∧ κ ⊆ S ∧
    ∀ y ∈ S, y ∈ κ ∨ Formula.satisfies_extensionalEq_iff_eq(y,κ) ∨
      Formula.satisfies_extensionalEq_iff_eq(y,a) ∨ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

theorem co_parameter_seed0_delta_l {n} (κ a x S : Term n) :
    (co_parameter_seed0_m κ a x S).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (.atom ..)
    (.forallMem _ (.disj (.mem ..) (.disj (.atom ..) (.disj (.atom ..) (.atom ..))))))))

theorem co_parameter_seed_exists_l (kp : M.Models KP) (κ a x : M.Domain) :
    ∃ S, Co_parameter_seed0_d κ a x S := by
  obtain_dep ⟨p,hp⟩ := KP.exists_pair kp κ a
  obtain_dep ⟨q,hq⟩ := KP.exists_pair kp x x
  obtain_dep ⟨r,hr⟩ := KP.exists_pair kp p q
  obtain_dep ⟨D,hD⟩ := KP.exists_union kp r
  obtain_dep ⟨e,he⟩ := KP.exists_pair kp κ D
  obtain_dep ⟨S,hS⟩ := KP.exists_union kp e
  have readD y : M.mem y D ↔ y = κ ∨ y = a ∨ y = x := by
    constructor
    · rintro hy
      obtain_dep ⟨z,hz,yz⟩ := (hD y).mp hy
      rcases (hr z).mp hz with rfl | rfl
      · exact ((hp y).mp yz).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (or_self_iff.mp ((hq y).mp yz)))
    · rintro (rfl | rfl | rfl)
      · exact (hD _).mpr ⟨p,(hr p).mpr (Or.inl rfl),(hp _).mpr (Or.inl rfl)⟩
      · exact (hD _).mpr ⟨p,(hr p).mpr (Or.inl rfl),(hp _).mpr (Or.inr rfl)⟩
      · exact (hD _).mpr ⟨q,(hr q).mpr (Or.inr rfl),(hq _).mpr (Or.inl rfl)⟩
  have inclD y (hy : M.mem y D) := (hS y).mpr ⟨D,(he D).mpr (Or.inr rfl),hy⟩
  refine_pack ⟨S,inclD κ ((readD κ).mpr (Or.inl rfl)),inclD a ((readD a).mpr (Or.inr (Or.inl rfl))),
    inclD x ((readD x).mpr (Or.inr (Or.inr rfl))),fun y hy => (hS y).mpr ⟨κ,(he κ).mpr (Or.inl rfl),hy⟩,?_⟩
  intro y hy
  obtain_dep ⟨z,hz,yz⟩ := (hS y).mp hy
  exact ((he z).mp hz).elim (fun eq => Or.inl (eq ▸ yz)) (fun eq => Or.inr ((readD y).mp (eq ▸ yz)))

variable (kp : M.Models KP) in
/-- 在实际相对层中寻找计数图，按全部序数给出相对构造类的 Hartogs 判据。 -/
set_predicate Co_constructible_omega_d / co_constructible_omega_m (S ω κ) in M using kp, kp.1, (kp_pair_l kp) :=
  ⟪KP.ord0_sat_l(κ) ∧
    ∀ α, KP.ord0_sat_l(α) → (α ∈ κ ↔
      ∃ f, la_sat_l(S,f) ∧ Formula.satisfies_isInjectionFromTo_iff(f,α,ω))⟫

/-- 共同传递种子下上传已有的构造层及其中的计数图。
    目标模型的 Hartogs 判据给出相对构造类计数图的上界。 -/
theorem co_constructible_omega_image_l (kp : M.Models KP) (kn : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {S ω κ : M.Domain} (h : Co_constructible_omega_d kp S ω κ)
    (height : N.IsHartogsNumber (kp_pair_l kn) (e κ) (e ω)) :
    Co_constructible_omega_d kn (e S) (e ω) (e κ) := by
  refine ⟨height.1,fun α oα => ⟨?_,?_⟩⟩
  · intro hα
    obtain ⟨a,ha,rfl⟩ := (ef κ α).mp hα
    obtain_dep ⟨f,⟨β,Y,⟨ob,layer⟩,fY⟩,inj⟩ := (h.2 a (h.1.mem ha)).mp ha
    exact ⟨e f,⟨e β,e Y,⟨image_ordinal_l e ei ef kp.1 (fun _ => KP.mem_minimal_exists_d kn) ob,
      ja_value_image_l e ei ef layer⟩,(image_member_l e ei ef).mpr fY⟩,image_injection_l e ei ef inj⟩
  · rintro ⟨f,_,inj⟩
    exact (height.2 α oα).mpr ⟨f,inj⟩

variable (kp : M.Models KP) in
/-- 参数的二值实数见证和规范传递种子可由同一条原公式运输。 -/
set_predicate Co_parameter_witness_d / co_parameter_witness_m (ω κ a x) in M using kp, kp.1 :=
  ⟪a ⊆ κ ∧ x ⊆ ω ∧
    ∃ S, Co_parameter_seed0_d(κ,a,x,S) ∧ Co_constructible_omega_d(S,ω,κ)⟫

theorem co_parameter_witness_image_l (kp : M.Models KP) (kn : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω κ a x : M.Domain} (h : Co_parameter_witness_d kp ω κ a x)
    (height : N.IsHartogsNumber (kp_pair_l kn) (e κ) (e ω)) :
    Co_parameter_witness_d kn (e ω) (e κ) (e a) (e x) := by
  have subset {s t : M.Domain} (hs : M.MemberSubset s t) : N.MemberSubset (e s) (e t) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := (ef s y).mp hy
    exact (ef t (e b)).mpr ⟨b,hs b hb,rfl⟩
  obtain_dep ⟨ak,xw,S,seed,ord⟩ := h
  let ρ : Env M 4 := ⟨fun i => [κ,a,x,S].get i,fun _ => S⟩
  let φ := co_parameter_seed0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have seed' := (co_parameter_seed0_sat_l kn.1 (image_env_l e ρ) ..).mp
    ((delta0_image_l e ei ef (co_parameter_seed0_delta_l ..) ρ (φ := φ)).mp
      ((co_parameter_seed0_sat_l kp.1 ρ ..).mpr seed))
  exact ⟨subset ak,subset xw,e S,seed',co_constructible_omega_image_l kp kn e ei ef ord height⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原条件的同一实数见证，经原史末箭头和实际传递包含进入准备模型。
    中间模型只需由原箭头得到 KP，无需准备模型对整个末模型初等。 -/
theorem co_parameter_stage_l {ω κ κ' a b x X c R Y d S T e U j : M.Domain}
    (hw : M.IsOmega ω) (wX : M.mem ω X) (xX : M.mem x X)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y) (trT : M.TransitiveSet T)
    (src : Smem_d I c X R) (last : Smem_d I d Y S) (dst : Smem_d I e T U)
    (kX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (kT : (smdl_structure_l I (R := U) dst.1.2.1).Models KP)
    (map : Smap_d I ω c d X Y j) (kk : Rd_entry_d κ κ' j) (ab : Rd_entry_d a b j)
    (yT : M.mem Y T)
    (h : Co_parameter_witness_d kX ⟨ω,wX⟩ ⟨κ,map.1.1.input_mem_of_pairMember kk⟩
      ⟨a,map.1.1.input_mem_of_pairMember ab⟩ ⟨x,xX⟩) :
    let inT (u : M.Domain) (hu : M.mem u Y) : {z // M.mem z T} := ⟨u,trT Y yT u hu⟩
    let ww := map.omega_l I Z hw trX trY src last wX
    let w := inT ω (map.1.1.output_mem_of_pairMember ww)
    let k := inT κ' (map.1.1.output_mem_of_pairMember kk)
    let b₀ := inT b (map.1.1.output_mem_of_pairMember ab)
    ∃ hₓ : M.mem x T, (smdl_structure_l I (R := U) dst.1.2.1).IsHartogsNumber (kp_pair_l kT) k w →
      Co_parameter_witness_d kT w k b₀ ⟨x,hₓ⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let K := smdl_structure_l I (R := S) last.1.2.1
  let D := smdl_structure_l I (R := U) dst.1.2.1
  let l : K.Domain → D.Domain := fun y => ⟨y.val,trT Y yT y.val y.property⟩
  have li : Function.Injective l := fun p q eq =>
    Subtype.ext (congrArg (fun r : D.Domain => r.val) eq)
  have lf (p : K.Domain) (y : D.Domain) : D.mem y (l p) ↔ ∃ q, K.mem q p ∧ l q = y := by
    rw [smem_member_l I dst.1 dst.2]
    exact (smem_full_l I last trY p y.val).trans (exists_congr fun q => and_congr_right fun _ =>
      ⟨fun eq => Subtype.ext (show (l q).val = y.val from eq),
        fun eq => congrArg (fun r : D.Domain => r.val) eq⟩)
  let ρ : Env L 4 := ⟨fun i => [⟨ω,wX⟩,⟨κ,map.1.1.input_mem_of_pairMember kk⟩,
    ⟨a,map.1.1.input_mem_of_pairMember ab⟩,⟨x,xX⟩].get i,fun _ => ⟨ω,wX⟩⟩
  have sub : M.MemberSubset x ω := (Formula.satisfies_subset_iff
    (image_env_l (M := L) (N := M) Subtype.val ρ) (.bound 3) (.bound 0)).mp
    ((smem_delta_image_l I src trX (φ := Formula.subset (.bound 3) (.bound 0)) (.atom ..) ρ).mp
      ((Formula.satisfies_subset_iff ρ (.bound 3) (.bound 0)).mpr h.2.1))
  have xx := ec_subset_omega_fixed_l Z hw trX trY src last map wX xX sub
  have ww := map.omega_l I Z hw trX trY src last wX
  let η : Env K 4 := ⟨fun i => [⟨ω,map.1.1.output_mem_of_pairMember ww⟩,
    ⟨κ',map.1.1.output_mem_of_pairMember kk⟩,⟨b,map.1.1.output_mem_of_pairMember ab⟩,
    ⟨x,map.1.1.output_mem_of_pairMember xx⟩].get i,fun _ => ⟨ω,map.1.1.output_mem_of_pairMember ww⟩⟩
  let φ := co_parameter_witness_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have kY := map.native_models_l Z hw src.1 last.1 kX
  have mid := (co_parameter_witness_sat_l kY η ..).mp
    ((smap_source_l I Z hw src.1 last.1 map φ (co_parameter_witness_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
      ρ η (Fin.cases ww (Fin.cases kk (Fin.cases ab (Fin.cases xx fun i => Fin.elim0 i))))).mp
        ((co_parameter_witness_sat_l kX ρ ..).mpr h))
  exact ⟨(l (η.bound 3)).property,fun height => co_parameter_witness_image_l kY kT l li lf mid height⟩

end YesMetaZFC.SetTheory.Pmax
