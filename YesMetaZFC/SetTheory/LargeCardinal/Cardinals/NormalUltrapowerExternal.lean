import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLos

/-! # 地面代数上的原始泛型超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I₀ : 𝒞.Interpretation M)
  {κ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d κ U)
include hU

omit hU in
private theorem nu_pred_symm_l {f g : Nu_rep_m I₀ κ} (h : Nu_pred_atom_d I₀ U Eq f g) :
    Nu_pred_atom_d I₀ U Eq g f := by
  obtain_dep ⟨A,hA,eq⟩ := h
  exact ⟨A,hA,fun i hi => (eq i hi).elim fun x ⟨y,ix,iy,e⟩ => ⟨y,x,iy,ix,e.symm⟩⟩

private theorem nu_pred_move_l {P : M.Domain → M.Domain → Prop} {f g f' g' : Nu_rep_m I₀ κ}
    (h : Nu_pred_atom_d I₀ U P f g) (hf : Nu_pred_atom_d I₀ U Eq f f')
    (hg : Nu_pred_atom_d I₀ U Eq g g') : Nu_pred_atom_d I₀ U P f' g' := by
  obtain_dep ⟨A,hA,a⟩ := h
  obtain_dep ⟨B,hB,b⟩ := hf
  obtain_dep ⟨C,hC,c⟩ := hg
  obtain_dep ⟨D,hD,dA,dB⟩ := hU.directed A B hA hB
  obtain_dep ⟨E,hE,eD,eC⟩ := hU.directed D C hD hC
  refine ⟨E,hE,fun i hi => ?_⟩
  obtain_dep ⟨x,y,ix,iy,xy⟩ := a i (dA i (eD i hi))
  obtain_dep ⟨a,a',ia,ia',eq⟩ := b i (dB i (eD i hi))
  obtain_dep ⟨b,b',ib,ib',same⟩ := c i (eC i hi)
  have x' := (f.function.2 i x a ix ia).trans eq
  have y' := (g.function.2 i y b iy ib).trans same
  exact ⟨a',b',ia',ib',x' ▸ y' ▸ xy⟩

private theorem nu_pred_refl_l (f : Nu_rep_m I₀ κ) : Nu_pred_atom_d I₀ U Eq f f :=
  ⟨κ,hU.top,fun _ hi => (f.total_l I₀ hi).imp fun _ h => ⟨_,h,h,rfl⟩⟩

noncomputable def nu_pred_setoid_l : Setoid (Nu_rep_m I₀ κ) where
  r := Nu_pred_atom_d I₀ U Eq
  iseqv := ⟨nu_pred_refl_l I₀ hU,fun h => nu_pred_symm_l I₀ h,
    fun h g => nu_pred_move_l I₀ hU h (nu_pred_refl_l I₀ hU _) g⟩

noncomputable abbrev Nu_pred_raw_m := Quotient (nu_pred_setoid_l I₀ hU)

noncomputable def nu_pred_class_l (f : Nu_rep_m I₀ κ) : Nu_pred_raw_m I₀ hU := Quotient.mk _ f

noncomputable def nu_pred_member_d (x y : Nu_pred_raw_m I₀ hU) : Prop :=
  Quotient.liftOn₂ x y (Nu_pred_atom_d I₀ U M.mem) (fun _ _ _ _ h g => propext
    ⟨fun m => nu_pred_move_l I₀ hU m h g,
      fun m => nu_pred_move_l I₀ hU m (nu_pred_symm_l I₀ h) (nu_pred_symm_l I₀ g)⟩)

theorem nu_pred_class_eq_l (f g : Nu_rep_m I₀ κ) :
    nu_pred_class_l I₀ hU f = nu_pred_class_l I₀ hU g ↔ Nu_pred_atom_d I₀ U Eq f g :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := nu_pred_setoid_l I₀ hU) h⟩

noncomputable def Nu_pred_image_d (x : M.Domain) (q : Nu_pred_raw_m I₀ hU) : Prop :=
  ∃ f : Nu_rep_m I₀ κ, Nu_const_d I₀ x f ∧ nu_pred_class_l I₀ hU f = q

theorem nu_pred_image_total_l (z : M.Models ZF) (x : M.Domain) : ∃ q, Nu_pred_image_d I₀ hU x q := by
  obtain_dep ⟨f,hf⟩ := nu_const_exists_l I₀ z (κ := κ) x
  exact ⟨nu_pred_class_l I₀ hU f,f,hf,rfl⟩

private theorem nu_pred_const_atom_l {P : M.Domain → M.Domain → Prop} {x y : M.Domain}
    {f g : Nu_rep_m I₀ κ} (hf : Nu_const_d I₀ x f) (hg : Nu_const_d I₀ y g) :
    Nu_pred_atom_d I₀ U P f g ↔ P x y := by
  refine ⟨?_,fun h => ⟨κ,hU.top,fun i hi => ⟨x,y,hf i hi,hg i hi,h⟩⟩⟩
  rintro ⟨A,hA,read⟩
  obtain_dep ⟨i,hi⟩ := hU.proper A hA
  obtain_dep ⟨a,b,ia,ib,ab⟩ := read i hi
  have iκ := hU.bounds A hA i hi
  exact (f.function.2 i a x ia (hf i iκ)) ▸ (g.function.2 i b y ib (hg i iκ)) ▸ ab

theorem nu_pred_image_eq_l {x y : M.Domain} {p q : Nu_pred_raw_m I₀ hU}
    (hx : Nu_pred_image_d I₀ hU x p) (hy : Nu_pred_image_d I₀ hU y q) : p = q ↔ x = y := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact (nu_pred_class_eq_l I₀ hU f g).trans (nu_pred_const_atom_l I₀ hU hf hg)

theorem nu_pred_image_member_l {x y : M.Domain} {p q : Nu_pred_raw_m I₀ hU}
    (hx : Nu_pred_image_d I₀ hU x p) (hy : Nu_pred_image_d I₀ hU y q) :
    nu_pred_member_d I₀ hU p q ↔ M.mem x y := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact nu_pred_const_atom_l I₀ hU hf hg

noncomputable def nu_pred_structure_l (z : M.Models ZF) : Structure.{u} where
  Domain := Nu_pred_raw_m I₀ hU
  mem := nu_pred_member_d I₀ hU
  nonempty := by
    obtain ⟨x⟩ := M.nonempty
    obtain_dep ⟨q,_⟩ := nu_pred_image_total_l I₀ hU z x
    exact ⟨q⟩

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
local_alias "N" => nu_pred_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) hU (ZFC.models_zf_l CM)

theorem nu_pred_los_l {n} (φ : Formula 0 n) (closed : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env N n) (read : ∀ i, ρ.bound i = nu_pred_class_l I hU (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d Z U φ r o :=
  nu_los_representatives_l CM hU (nu_pred_class_l I hU)
    (fun x => Quotient.exists_rep x) (fun _ _ => Iff.rfl) φ closed r ρ read o

/-- 用实际代表逐点读出源语言公式。见证函数、投影及所用滤子均取原构造。 -/
theorem nu_pred_project_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env N n) (read : ∀ i, ρ.bound i = nu_pred_class_l I hU (r i)) (o : M.Domain) :
    Formula.satisfies ρ φ ↔ ∃ A, U A ∧ ∀ ξ, M.mem ξ A → ∃ v : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (v i) (r i).graph) ∧ Formula.satisfies (⟨v,fun _ => o⟩ : Env M n) φ := by
  refine (source_core_sat_l φ ρ).symm.trans
    ((nu_pred_los_l hU CM (source_core_l φ) (source_core_closed_l φ closed) r ρ read o).trans ?_)
  exact exists_congr fun A => and_congr_right fun _ => forall_congr' fun ξ =>
    imp_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => source_core_sat_l φ (⟨v,fun _ => o⟩ : Env M n)

theorem nu_pred_models_zfc_l : (N).Models ZFC := by
  refine ⟨⟨?_⟩,?_⟩
  · intro a b same
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        obtain ⟨o⟩ := M.nonempty
        let r : Fin 2 → Nu_rep_m I κ := Fin.cases f (fun _ => g)
        let ρ : Env N 2 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU f⟩
        let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
        have holds := (nu_pred_los_l hU CM φ (st_eq_closed_l _ _ rfl rfl) r ρ (fun _ => rfl) o).mp
          ((source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same)
        obtain_dep ⟨A,hA,truth⟩ := holds
        apply (nu_pred_class_eq_l I hU f g).mpr
        refine ⟨A,hA,fun i hi => ?_⟩
        obtain_dep ⟨w,hw,h⟩ := truth i hi
        exact ⟨w 0,w 1,hw 0,hw 1,(st_eq_sat_l Z.1 (⟨w,fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩
  · intro s hs free
    obtain ⟨o⟩ := M.nonempty
    let r : Fin 0 → Nu_rep_m I κ := Fin.elim0
    let ρ : Env N 0 := ⟨Fin.elim0,free⟩
    let φ := source_core_l s.formula
    have ground := (source_core_sat_l s.formula (⟨Fin.elim0,fun _ => o⟩ : Env M 0)).mpr (CM.2 s hs (fun _ => o))
    have holds : Nu_holds_d Z U φ r o := ⟨κ,hU.top,fun _ _ => ⟨Fin.elim0,fun i => Fin.elim0 i,ground⟩⟩
    exact (source_core_sat_l s.formula ρ).mp ((nu_pred_los_l hU CM φ
      (source_core_closed_l s.formula s.freeClosed) r ρ (fun i => Fin.elim0 i) o).mpr holds)

/-- 真实常值关系对全公式初等。 -/
theorem nu_pred_elementary_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M n) (τ : Env N n) (images : ∀ i, Nu_pred_image_d I hU (ρ.bound i) (τ.bound i)) :
    Formula.satisfies τ φ ↔ Formula.satisfies ρ φ := by
  obtain_dep ⟨r,hr⟩ := wt_collect_l images
  obtain ⟨o⟩ := M.nonempty
  let ψ := source_core_l φ
  have core := source_core_closed_l φ closed
  refine (source_core_sat_l φ τ).symm.trans ((nu_pred_los_l hU CM ψ core r τ (fun i => (hr i).2.symm) o).trans ?_)
  constructor
  · rintro ⟨A,hA,truth⟩
    obtain_dep ⟨i,hi⟩ := hU.proper A hA
    obtain_dep ⟨w,hw,yes⟩ := truth i hi
    have same : w = ρ.bound := funext fun j => (r j).function.2 i (w j) (ρ.bound j) (hw j)
      ((hr j).1 i (hU.bounds A hA i hi))
    exact (source_core_sat_l φ ρ).mp ((pure_closed_env_l ψ core same).mp yes)
  · intro yes
    exact ⟨κ,hU.top,fun i hi => ⟨ρ.bound,fun j => (hr j).1 i hi,
      (pure_closed_env_l ψ core (ρ := (⟨ρ.bound,fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr
        ((source_core_sat_l φ ρ).mpr yes)⟩⟩

theorem nu_pred_entry_l {x y e : M.Domain} {p q g : (N).Domain}
    (hx : Nu_pred_image_d I hU x p) (hy : Nu_pred_image_d I hU y q) (he : Nu_pred_image_d I hU e g) :
    Rd_entry_d p q g ↔ Rd_entry_d x y e := by
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  let J := kp_pair_l (ZF.modelsKP nZ)
  let σ : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => e)),fun _ => e⟩
  let τ : Env N 3 := ⟨Fin.cases p (Fin.cases q (fun _ => g)),fun _ => g⟩
  let ψ : Formula 1 3 := Formula.orderedPairMem kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have hc : ψ.FreeClosed := Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_orderedPairMem_iff J τ ..).symm.trans
    ((nu_pred_elementary_l hU CM ψ hc σ τ (Fin.cases hx (Fin.cases hy fun _ => he))).trans
      (Formula.satisfies_orderedPairMem_iff I σ ..))

theorem nu_pred_injection_l {X Y e : M.Domain} {P Q g : (N).Domain}
    (hX : Nu_pred_image_d I hU X P) (hY : Nu_pred_image_d I hU Y Q) (he : Nu_pred_image_d I hU e g)
    (inj : M.IsSetInjectionFromTo I e X Y) :
    (N).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)))) g P Q := by
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  let J := kp_pair_l (ZF.modelsKP nZ)
  let ρ : Env M 3 := ⟨Fin.cases e (Fin.cases X (fun _ => Y)),fun _ => Y⟩
  let τ : Env N 3 := ⟨Fin.cases g (Fin.cases P (fun _ => Q)),fun _ => Q⟩
  let φ : Formula 1 3 := Formula.isInjectionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have fc : φ.FreeClosed := Formula.isInjectionFromTo_freeClosed _ _ _ _ rfl rfl rfl
  exact (Formula.satisfies_isInjectionFromTo_iff J nZ.1 τ ..).mp
    ((nu_pred_elementary_l hU CM φ fc ρ τ (Fin.cases he (Fin.cases hX fun _ => hY))).mpr
      ((Formula.satisfies_isInjectionFromTo_iff I Z.1 ρ ..).mpr inj))

end
end YesMetaZFC.SetTheory.LargeCardinal
