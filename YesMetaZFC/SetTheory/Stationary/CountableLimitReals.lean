import YesMetaZFC.SetTheory.Stationary.CountableRankCollapse
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! # 原始直极限实数集的真实坍塌 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 原始极限的整个 Baire 空间成为扩张中的实际集合。其成员恰是传递秩段中的真实自然数函数。 -/
theorem cr_rank_reals_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {q j f D : E.Domain} {b : (N).Domain}
    (ib : Cr_image_d hZFC h W b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (nd : Nonempty {x // E.mem x D}) (model : (rt_model_l D nd).Models ZFC) :
    ∃ A w r, Cr_image_d hZFC h ω w ∧ Baire_d J w r ∧
      Cr_rank_copy_d hZFC h e q j f w (e ω) ∧ Cr_rank_copy_d hZFC h e q j f r A ∧
      (∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x) ∧
      ∀ x, E.mem x A ↔ ∃ p, (N).mem p r ∧ Cr_rank_copy_d hZFC h e q j f p x := by
  obtain_dep ⟨B,space⟩ := ZF.exists_functionSpace Z I ω ω
  have hw := ZF.v_ordinal_mem_l I Z h.rank above
  have hB := ZF.v_function_space_mem_l I Z h.rank regular.isLimitOrdinal hw (fun _ hx => hx) space
  obtain_dep ⟨w,iw⟩ := cr_image_total_l hZFC h ω
  obtain_dep ⟨r,ir⟩ := cr_image_total_l hZFC h B
  have ground x y {p q : (N).Domain} (ix : Cr_image_d hZFC h x p) (iy : Cr_image_d hZFC h y q) :
      (N).mem p q ↔ M.mem x y := by
    let σ : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    let τ : Env (N) 2 := ⟨Fin.cases p (fun _ => q),fun _ => p⟩
    exact (cr_ground_elementary_l hZFC h (.mem (.bound 0) (.bound 1)) (by decide) σ τ
      (Fin.cases ix (fun _ => iy))).symm
  have wb := (ground _ _ iw ib).mpr hw
  have rb := (ground _ _ ir ib).mpr hB
  obtain_dep ⟨v,wv⟩ := (rel.left w).mp wb
  obtain_dep ⟨A,rA⟩ := (rel.left r).mp rb
  obtain_dep ⟨t,it⟩ := cr_image_total_l hZFC h m
  obtain_dep ⟨_,trans,_,m₀⟩ := cr_rank_model_l hZFC h iw it ib above regular strong
  let σ : Env M 2 := ⟨Fin.cases ω (fun _ => B),fun _ => ω⟩
  let τ : Env (N) 2 := ⟨Fin.cases w (fun _ => r),fun _ => w⟩
  let φ : Formula 1 2 := baire_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
  have closed := baire_free_l (𝒞 := kpair_convention_l) (.bound (0 : Fin 2)) (.bound 1) rfl rfl
  have source : Baire_d J w r := (baire_sat_l J NZ.1 τ (.bound 0) (.bound 1)).mp
    ((cr_ground_elementary_l hZFC h φ closed σ τ (Fin.cases iw (fun _ => ir))).mp
      ((baire_sat_l I Z.1 σ (.bound 0) (.bound 1)).mpr ⟨h.omega,space⟩))
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨w,wb⟩⟩
  let w₀ : (rt_model_l b nb).Domain := ⟨w,wb⟩
  let r₀ : (rt_model_l b nb).Domain := ⟨r,rb⟩
  let v₀ : (rt_model_l D nd).Domain := ⟨v,(rel.right v).mpr ⟨w,wv⟩⟩
  let A₀ : (rt_model_l D nd).Domain := ⟨A,(rel.right A).mpr ⟨r,rA⟩⟩
  let ξ : Env (rt_model_l b nb) 2 := ⟨Fin.cases w₀ (fun _ => r₀),fun _ => w₀⟩
  let ν : Env (rt_model_l D nd) 2 := ⟨Fin.cases v₀ (fun _ => A₀),fun _ => v₀⟩
  have φξ : Formula.satisfies ξ φ := by
    let hK := ZF.modelsKP (ZFC.models_zf_l m₀)
    apply (baire_sat_l (kp_pair_l hK) m₀.1 ξ (.bound 0) (.bound 1)).mpr
    exact ⟨rt_omega_l trans nb NZ.1 w₀ source.1,fun x => (source.2 x.val).trans
      ⟨fun hf => fn0_function_l hK ((rt_fn_l trans nb NZ.1 w₀ w₀ x).mpr (fn0_of_function_l (ZF.modelsKP NZ) hf)),
        fun hf => fn0_function_l (ZF.modelsKP NZ) ((rt_fn_l trans nb NZ.1 w₀ w₀ x).mp (fn0_of_function_l hK hf))⟩⟩
  have moved := (rel.truth_l hZFC h nb nd φ closed ξ ν (Fin.cases wv (fun _ => rA))).mp φξ
  have localReal : (rt_model_l D nd).IsOmega v₀ ∧
      ∀ x : (rt_model_l D nd).Domain, E.mem x.val A ↔ Fn0_d v₀ v₀ x := by
    let hK := ZF.modelsKP (ZFC.models_zf_l model)
    have h := (baire_sat_l (kp_pair_l hK) model.1 ν (.bound 0) (.bound 1)).mp moved
    exact ⟨h.1,fun x => (h.2 x).trans ⟨fn0_of_function_l hK,fn0_function_l hK⟩⟩
  have ew := image_omega_l (hEN := hE.1) e inj full Z (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP hE)) h.omega
    (fun T => KP.difference_exists_d (ZF.modelsKP hE) T (e ω))
  have eq : v = e ω := rt_omega_eq_l td nd (ZF.modelsKP hE) ew v₀
    (localReal.1.isOrdinal (ZF.modelsKP (ZFC.models_zf_l model))) localReal.1
  refine_pack ⟨A,w,r,iw,source,eq ▸ wv,rA,?_,?_⟩
  · intro x
    refine ⟨fun hx => ?_,fun ⟨hx,fn⟩ => ?_⟩
    · have hxD := td A A₀.property x hx
      exact ⟨hxD,eq ▸ (rt_fn_l td nd hE.1 v₀ v₀ ⟨x,hxD⟩).mp ((localReal.2 ⟨x,hxD⟩).mp hx)⟩
    · have fn' : Fn0_d v v x := eq.symm ▸ fn
      exact (localReal.2 ⟨x,hx⟩).mpr ((rt_fn_l td nd hE.1 v₀ v₀ ⟨x,hx⟩).mpr fn')
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨p,px⟩ := (rel.right x).mp (td A A₀.property x hx)
      exact ⟨p,(rel.compare p r x A px rA).2.mpr hx,px⟩
    · rintro ⟨p,hp,px⟩
      exact (rel.compare p r x A px rA).2.mp hp

end YesMetaZFC.SetTheory.Stationary
