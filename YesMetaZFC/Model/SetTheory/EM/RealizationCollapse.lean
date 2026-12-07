import YesMetaZFC.Model.SetTheory.EM.ReverseRealization
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 同一实际项商的传递坍塌 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative Descriptive
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 坍塌同一个全内部项商。坍塌后的嵌入是实际集合图，其像精确等于平坦项值域。 -/
theorem bq_collapse_def_l
    {ω κ c X R B H J D Cw Sw T Dw K Cf Q S P Tf A F L V C₀ T₀ P₀ D₀ f₀ E q Q₀ v R₀ : M.Domain} {W : Theory}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H)
    (sub : M.MemberSubset L H) (lκ : M.MemberSubset L κ)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models W)
    (witness : ∀ {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
      (t : Fin n → Bq_term_m I ω B κ T L),
      (∀ i, Wt_eval_d I K bp_seed_l (St_realize_m I (t i).val) (ρ.bound i).val) →
      (∃ x, φ.denote ρ x) → ∃ x, φ.denote ρ x ∧
        ∃ s : Bq_term_m I ω B κ T L, Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x.val)
    (forward : ∀ (s : Bq_term_m I ω B κ T L) x,
      Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x → ∃ t, Rd_entry_d t x f₀)
    (standard : Omega_std_d ω)
    (flat : Et_flat_d I ω c X B V C₀ T₀ P₀ D₀ f₀)
    (seeds : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L)
    (quo : Et_quotient_d D₀ f₀ X R E q Q₀ v R₀) :
    ∃ C f k, Wc_iso_d Q₀ R₀ C f ∧
      M.IsSetInjectionFromTo I k C X ∧
      (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f ∧ Rd_entry_d q x v) ∧
      (∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f₀) ∧
      (∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y)) ∧
      ∃ nc : Nonempty {x // M.mem x C}, (rt_model_l C nc).Models W ∧
        ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
          (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) := by
  let kp := ZF.modelsKP z
  let ext := smem_ext_l I source.1 source.2 tr z.1
  let Γ := bq_structure_l z hw ord source.1 hκX hBX weak ext family bp ind sub
  let π := bq_realize_l z hw ord source.1 hκX hBX weak ext family bp ind sub
  have elem := bq_witness_elementary_l z hw ord source tr hκX hBX weak family bp ind sub native witness
  have gs (g : {x // M.mem x B} ⊕ {x // M.mem x κ}) : M.mem (bp_seed_l g) X := by
    cases g with
    | inl a => exact hBX a.val a.property
    | inr a => exact hκX a.val a.property
  have total (s : Γ.Domain) := wt_value_total_l I kp hw weak bp_seed_l gs (π s)
  have ff := fn0_of_function_l kp flat.graph
  obtain_dep ⟨Y,vf,range,onto⟩ := quo.range_l z ff
  obtain ⟨s⟩ := Γ.nonempty
  obtain_dep ⟨x,hx,sx⟩ := total s
  have in_range (s : Γ.Domain) {x} (sx : Wt_value_d I K bp_seed_l (π s) x) : ∃ t, Rd_entry_d t x f₀ := by
    obtain_dep ⟨p,e⟩ := Quotient.exists_rep s
    exact forward p x (show Wt_value_d I K bp_seed_l (π (Quotient.mk _ p)) x from e.symm ▸ sx)
  obtain_dep ⟨a,ha,ax⟩ := onto x ((range x).mpr (in_range s sx))
  let U : Structure.{u} := ⟨{a // M.mem a Q₀},⟨⟨a,ha⟩⟩,fun a b => Rd_entry_d a.val b.val R₀⟩
  let J (s : Γ.Domain) (a : U.Domain) := ∃ x, Wt_value_d I K bp_seed_l (π s) x ∧ Rd_entry_d a.val x v
  have left (s : Γ.Domain) : ∃ a, J s a := by
    obtain_dep ⟨x,_,sx⟩ := total s
    obtain_dep ⟨a,ha,ax⟩ := onto x ((range x).mpr (in_range s sx))
    exact ⟨⟨a,ha⟩,x,sx,ax⟩
  have right (a : U.Domain) : ∃ s, J s a := by
    obtain_dep ⟨x,xy,ax⟩ := vf.2.1 a.val a.property
    obtain_dep ⟨t,tx⟩ := (range x).mp xy
    obtain_dep ⟨s,sx⟩ := bq_reverse_l z hw source tr weak flat (fun x hx => (seeds x).mp hx) lκ standard tx
    exact ⟨Quotient.mk _ s,x,sx,ax⟩
  have single {s : Γ.Domain} {a b : U.Domain} (sa : J s a) (sb : J s b) : a = b := by
    obtain_dep ⟨x,sx,ax⟩ := sa
    obtain_dep ⟨y,sy,by₀⟩ := sb
    exact Subtype.ext (quo.injective _ _ x ax (wt_value_unique_l I z.1 weak.graph.1 bp_seed_l (π s) sy sx ▸ by₀))
  have mem {s t : Γ.Domain} {a b : U.Domain} (sa : J s a) (tb : J t b) : Γ.mem s t ↔ U.mem a b := by
    obtain_dep ⟨x,sx,ax⟩ := sa
    obtain_dep ⟨y,ty,by₀⟩ := tb
    refine (bq_member_value_l z hw ord source.1 hκX hBX weak ext family bp ind sub s t).trans ?_
    exact ⟨fun ⟨x',y',sx',ty',edge⟩ => (quo.atoms _ _ _ _ ax by₀).mpr
      (wt_value_unique_l I z.1 weak.graph.1 bp_seed_l (π s) sx' sx ▸
        wt_value_unique_l I z.1 weak.graph.1 bp_seed_l (π t) ty' ty ▸ edge),
      fun edge => ⟨x,y,sx,ty,(quo.atoms _ _ _ _ ax by₀).mp edge⟩⟩
  have model := pc_models_l J left right (fun {_ _ _ _} => mem) (fun {_ _ _} => single) elem.1
  have eq : Wc_ext_d Q₀ R₀ := fun a ha b hb h =>
    congrArg Subtype.val (model.1.eq_of_same_members (⟨a,ha⟩ : U.Domain) (⟨b,hb⟩ : U.Domain) (fun x => h x.val x.property))
  have wf : Wf_rel_d X R := by
    intro Y _ hn
    obtain_dep ⟨a,ha,min⟩ := KP.mem_minimal_exists_d kp hn
    exact ⟨a,ha,fun b hb ba => min b hb ((source.2 b a).mp ba).2.2⟩
  obtain_dep ⟨C,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP z) (ZF.separates_l z) (quo.wf_l z wf) eq
  obtain_dep ⟨g,gf,gspec⟩ := ZF.exists_inverseBijectionWithPairs z I (iso.bijection_l kp)
  obtain_dep ⟨k,kf,ks⟩ := ZF.exists_compositionFunction z I gf.1.1 (fn0_function_l kp quo.values)
  have chart a x : Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f ∧ Rd_entry_d q x v :=
    (ks a x).trans ⟨fun ⟨_,q,aq,qx⟩ => ⟨q,(gspec a q).mp aq,qx⟩,
      fun ⟨q,qa,qx⟩ => ⟨(iso.function.bound_l qa).2,q,(gspec a q).mpr qa,qx⟩⟩
  have ki : M.IsSetInjectionFromTo I k C X := ⟨kf,by
    intro a b x ax bx
    obtain_dep ⟨q,qa,qx⟩ := (chart a x).mp ax
    obtain_dep ⟨q',qb,q'x⟩ := (chart b x).mp bx
    exact (fn0_function_l kp iso.function).1.2 q a b qa (quo.injective q q' x qx q'x ▸ qb)⟩
  have km a b x y (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) : M.mem a b ↔ M.mem x y := by
    obtain_dep ⟨q,qa,qx⟩ := (chart a x).mp ax
    obtain_dep ⟨p,pb,py⟩ := (chart b y).mp by₀
    exact (iso.member q (iso.function.bound_l qa).1 p (iso.function.bound_l pb).1 a (iso.function.bound_l qa).2
      b (iso.function.bound_l pb).2 qa pb).symm.trans ((quo.atoms _ _ _ _ qx py).trans
      ((source.2 x y).trans ⟨fun h => h.2.2,fun h => ⟨(quo.values.bound_l qx).2,(quo.values.bound_l py).2,h⟩⟩))
  obtain_dep ⟨c,hc,_⟩ := iso.function.2.1 a ha
  let nc : Nonempty {x // M.mem x C} := ⟨⟨c,hc⟩⟩
  let V (a : U.Domain) (b : (rt_model_l C nc).Domain) := Rd_entry_d a.val b.val f
  have lV (a : U.Domain) : ∃ b, V a b := (iso.function.2.1 a.val a.property).elim fun b h => ⟨⟨b,h.1⟩,h.2⟩
  have rV (b : (rt_model_l C nc).Domain) : ∃ a, V a b := (iso.onto b.val b.property).elim fun a h => ⟨⟨a,h.1⟩,h.2⟩
  have mV {a b : U.Domain} {x y : (rt_model_l C nc).Domain} (ax : V a x) (by₀ : V b y) :
      U.mem a b ↔ (rt_model_l C nc).mem x y := iso.member _ a.property _ b.property _ x.property _ y.property ax by₀
  refine_pack ⟨C,f,k,iso,ki,chart,?_,km,nc,
    pc_models_l V lV rV (fun {_ _ _ _} => mV)
      (fun {a _ _} h h' => Subtype.ext ((fn0_function_l kp iso.function).1.2 a.val _ _ h h')) model,?_⟩
  · intro x
    constructor
    · rintro ⟨a,ax⟩
      obtain_dep ⟨q,_,qx⟩ := (chart a x).mp ax
      exact (range x).mp (vf.bound_l qx).2
    · intro hx
      obtain_dep ⟨q,hq,qx⟩ := onto x ((range x).mpr hx)
      obtain_dep ⟨a,_,qa⟩ := iso.function.2.1 q hq
      exact ⟨a,(chart a x).mpr ⟨q,qa,qx⟩⟩
  · intro n φ closed ρ τ h
    obtain_dep ⟨a,ha⟩ := wt_collect_l fun i => (chart _ _).mp (h i)
    let σ : Env U n := ⟨fun i => ⟨a i,(iso.function.bound_l (ha i).1).1⟩,fun _ => ⟨_,(quo.values.bound_l ax).1⟩⟩
    obtain_dep ⟨s,hs⟩ := wt_collect_l fun i => right (σ.bound i)
    obtain ⟨s₀⟩ := Γ.nonempty
    let η : Env Γ n := ⟨s,fun _ => s₀⟩
    have values i : Wt_value_d I K bp_seed_l (π (η.bound i)) (τ.bound i).val := by
      obtain_dep ⟨x,sx,ax⟩ := hs i
      exact (fn0_function_l kp quo.values).1.2 (a i) x _ ax (ha i).2 ▸ sx
    exact (pc_formula_l V lV rV (fun {_ _ _ _} => mV) φ closed σ ρ (fun i => (ha i).1)).symm.trans
      ((pc_formula_l J left right (fun {_ _ _ _} => mem) φ closed η σ hs).symm.trans (elem.2 φ closed η τ values))

theorem bq_collapse_l {ω κ c X R B H J D Cw Sw T Dw K Cf Q S P Tf A F L V C₀ T₀ P₀ D₀ f₀ E q Q₀ v R₀ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H)
    (sub : M.MemberSubset L H) (lκ : M.MemberSubset L κ)
    (ωX : M.mem ω X) {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native)) (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,weak.point⟩)
    (cover : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) x)
    (standard : Omega_std_d ω)
    (flat : Et_flat_d I ω c X B V C₀ T₀ P₀ D₀ f₀) (seeds : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L)
    (quo : Et_quotient_d D₀ f₀ X R E q Q₀ v R₀) :
    ∃ C f k, Wc_iso_d Q₀ R₀ C f ∧
      M.IsSetInjectionFromTo I k C X ∧
      (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f ∧ Rd_entry_d q x v) ∧
      (∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f₀) ∧
      (∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y)) ∧
      ∃ nc : Nonempty {x // M.mem x C}, (rt_model_l C nc).Models ZF ∧
        ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
          (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) :=
  bq_collapse_def_l z hw ord source tr hκX hBX weak family bp ind sub lκ native
    (bq_relative_witness_l z hw source weak ωX native space cover)
    (fun s _ sx => (bq_flat_l z hw ord source tr hκX hBX weak flat (fun x hx => (seeds x).mpr (Or.inl hx))
      (fun x hx => (seeds x).mpr (Or.inr hx)) ωX native space s sx).imp (fun _ h => h.1)) standard flat seeds quo

/-- 单实数情形坍塌原全内部项商，实际像与同一蓝图的标准项像完全相同。 -/
theorem bq_singleton_collapse_l
    {ω κ c X R x B H J D Cw Sw T Dw K Cf Q S P Tf A F L V C₀ T₀ P₀ D₀ f₀ E q Q₀ v R₀ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d I c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H)
    (sub : M.MemberSubset L H) (lκ : M.MemberSubset L κ) (single : ∀ y, M.mem y B ↔ y = x)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (cover : ∀ y : (rt_model_l X nx).Domain, Ob_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) y)
    (standard : Omega_std_d ω)
    (flat : Et_flat_d I ω c X B V C₀ T₀ P₀ D₀ f₀) (seeds : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L)
    (quo : Et_quotient_d D₀ f₀ X R E q Q₀ v R₀) :
    ∃ C f k, Wc_iso_d Q₀ R₀ C f ∧
      M.IsSetInjectionFromTo I k C X ∧
      (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f ∧ Rd_entry_d q x v) ∧
      (∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f₀) ∧
      (∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y)) ∧
      ∃ nc : Nonempty {x // M.mem x C}, (rt_model_l C nc).Models ZFC ∧
        ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
          (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ) := by
  let N := rt_model_l X nx
  let u : N.Domain := ⟨B,weak.point⟩
  have xB := (single x).mpr rfl
  let a : N.Domain := ⟨x,hBX x xB⟩
  let ψ : UnarySchema 1 := {code := closedₛ pair0_m .newest (.bound 1) (.bound 1)}
  have one (y : N.Domain) : N.mem y u ↔ y = a := (single y.val).trans
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact bq_collapse_def_l z hw ord source tr hκX hBX weak family bp ind sub lκ (ja_ob_zfc_l native u cover)
    (bq_singleton_witness_l z hw source weak single tr native cover)
    (fun s y sy => (bq_flat_def_l z hw ord source tr hκX hBX weak flat (fun x hx => (seeds x).mpr (Or.inl hx))
      (fun x hx => (seeds x).mpr (Or.inr hx)) ψ (fun _ => a) (fun _ => Or.inl xB)
      (ja_singleton_parameter_l native.1 one) s sy).imp (fun _ h => h.1)) standard flat seeds quo

end YesMetaZFC.SetTheory.Internal
