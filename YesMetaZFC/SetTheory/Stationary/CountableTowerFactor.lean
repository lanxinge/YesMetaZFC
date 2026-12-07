import YesMetaZFC.SetTheory.Stationary.CountableTower
import YesMetaZFC.SetTheory.Stationary.FullTowerLos

/-! # 可数塔原始商到全塔原始商的初等因子 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "hKP" => ZF.modelsKP hZF

variable {Q P R S : M.Domain} {G : M.Domain → Prop}
  (lowOrder : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
  (low : Generic_d M Q R Q (fun a => M.mem a Q ∧ G a))
  (highOrder : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (high : Generic_d M P S P G)

/-- 因子只遗忘低塔条件资格，原条件、支撑和函数图均保持字面相同。 -/
noncomputable def ct_factor_rep_l (r : Ft_rep_m I (fun a => M.mem a Q ∧ G a)) : Ft_rep_m I G :=
  ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,r.generic.2⟩

noncomputable def ct_factor_l : Ft_raw_m hZF lowOrder low → Ft_raw_m hZF highOrder high :=
  Quotient.lift (fun r => ft_class_l hZF highOrder high (ct_factor_rep_l hZF r)) (by
    intro r s h
    change Ft_eq_d I r s at h
    obtain_dep ⟨a,ha,hr,hs,eq⟩ := h
    exact (ft_class_eq_l hZF highOrder high ..).mpr ⟨a,ha.2,hr,hs,eq⟩)

theorem ct_factor_class_l (r : Ft_rep_m I (fun a => M.mem a Q ∧ G a)) :
    ct_factor_l hZF lowOrder low highOrder high (ft_class_l hZF lowOrder low r) =
      ft_class_l hZF highOrder high (ct_factor_rep_l hZF r) := rfl

theorem ct_factor_image_l {x : M.Domain} {q : Ft_raw_m hZF lowOrder low}
    (image : Ft_image_d hZF lowOrder low x q) :
    Ft_image_d hZF highOrder high x (ct_factor_l hZF lowOrder low highOrder high q) := by
  obtain_dep ⟨r,constant,eq⟩ := image
  exact ⟨ct_factor_rep_l hZF r,constant,congrArg (ct_factor_l hZF lowOrder low highOrder high) eq⟩

variable {ω δ V W : M.Domain} (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V Q)
  (full : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W P)

include hω rank carrier full lowOrder low highOrder high in
/-- 若高塔真而低塔的二择给出否定，同一高泛型中的共同加强会在实际点上同时满足正反。 -/
theorem ct_factor_holds_l {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed)
    (r : Fin n → Ft_rep_m I (fun a => M.mem a Q ∧ G a)) (o : M.Domain) :
    Ft_holds_d hZF φ r o ↔ Ft_holds_d hZF φ (fun i => ct_factor_rep_l hZF (r i)) o := by
  let s : Fin n → Ft_rep_m I G := fun i => ct_factor_rep_l hZF (r i)
  constructor
  · rintro ⟨a,ha,cover,truth⟩
    exact ⟨a,ha.2,cover,truth⟩
  · rintro ⟨a,ha,cover,truth⟩
    obtain_dep ⟨b,hb,cb⟩ := ft_common_reps_l hZF lowOrder low r
    obtain_dep ⟨c,hc,below,decided⟩ := ft_generic_decides_l hZF hω rank (Ct_carrier_d.refines_l _ carrier) lowOrder low hb
      (ft_point_schema_m φ closed) (ft_parameter_env_l hKP r o)
    have cc : Ft_cover_d hZF c r := fun i => ft_le_trans_l hZF.1 below (cb i)
    rcases decided with yes | no
    · exact ⟨c,hc,cc,fun z hz => (ft_point_schema_sat_l hKP φ closed r o z).mp (yes z hz)⟩
    · obtain_dep ⟨d,hd,hda,hdc⟩ := ft_generic_common_l highOrder high ha hc.2
      obtain_dep ⟨z,hz⟩ := ft_generic_point_l hZF full high hd
      have notPoint : ∀ z, M.mem z c → Ft_point_d hKP (.neg φ) s o z := by
        intro z hz
        apply (ft_point_neg_l hZF φ s o cc hz).mpr
        exact fun h => no z hz ((ft_point_schema_sat_l hKP φ closed r o z).mpr h)
      have pos := ft_point_refine_l hZF φ s o cover hda truth z hz
      have neg := ft_point_refine_l hZF (.neg φ) s o cc hdc notPoint z hz
      exact ((ft_point_neg_l hZF φ s o (fun i => ft_le_trans_l hZF.1 hdc (cc i)) hz).mp neg pos).elim

private theorem ct_holds_eq_l {T : M.Domain → Prop} (r s : Ft_rep_m I T) (o : M.Domain) :
    Ft_holds_d hZF (st_eq_m (.bound 0) (.bound 1) : Formula 0 2)
      (Fin.cases r (Fin.cases s Fin.elim0)) o ↔ Ft_eq_d I r s := by
  constructor
  · rintro ⟨a,ha,cover,truth⟩
    exact ⟨a,ha,cover 0,cover 1,fun z hz => by
      obtain_dep ⟨w,values,eq⟩ := truth z hz
      exact ⟨w 0,w 1,values 0,values 1,(st_eq_sat_l hZF.1 _ (.bound 0) (.bound 1)).mp eq⟩⟩
  · rintro ⟨a,ha,hr,hs,eq⟩
    refine ⟨a,ha,Fin.cases hr (Fin.cases hs (fun i => Fin.elim0 i)),fun z hz => ?_⟩
    obtain_dep ⟨x,y,hx,hy,eq⟩ := eq z hz
    let v : Fin 2 → M.Domain := Fin.cases x (Fin.cases y Fin.elim0)
    let ρ : Env M 2 := ⟨v,fun _ => o⟩
    exact ⟨v,Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)),
      (st_eq_sat_l hZF.1 ρ (.bound 0) (.bound 1)).mpr eq⟩

include hω rank carrier full lowOrder low highOrder high in
theorem ct_factor_injective_l :
    Function.Injective (ct_factor_l hZF lowOrder low highOrder high) := by
  intro q p
  induction q using Quotient.inductionOn with
  | h r =>
    induction p using Quotient.inductionOn with
    | h s =>
      intro eq
      obtain ⟨o⟩ := M.nonempty
      let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
      let f : Fin 2 → Ft_rep_m I (fun a => M.mem a Q ∧ G a) := Fin.cases r (Fin.cases s Fin.elim0)
      have rep := (ft_class_eq_l hZF highOrder high ..).mp eq
      have highTruth := (ct_holds_eq_l hZF _ _ o).mpr rep
      have ef : (fun i => ct_factor_rep_l hZF (f i)) =
          Fin.cases (ct_factor_rep_l hZF r) (Fin.cases (ct_factor_rep_l hZF s) Fin.elim0) :=
        funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))
      have holds := (ct_factor_holds_l hZF lowOrder low highOrder high hω rank carrier full
        φ (st_eq_closed_l _ _ rfl rfl) f o).mpr (ef.symm ▸ highTruth)
      exact (ft_class_eq_l hZF lowOrder low ..).mpr ((ct_holds_eq_l hZF r s o).mp holds)

include hω rank carrier full lowOrder low highOrder high in
theorem ct_factor_member_l (q p : Ft_raw_m hZF lowOrder low) :
    ft_member_d hZF highOrder high (ct_factor_l hZF lowOrder low highOrder high q)
      (ct_factor_l hZF lowOrder low highOrder high p) ↔ ft_member_d hZF lowOrder low q p := by
  induction q using Quotient.inductionOn with
  | h r =>
    induction p using Quotient.inductionOn with
    | h s =>
      obtain ⟨o⟩ := M.nonempty
      let f : Fin 2 → Ft_rep_m I (fun a => M.mem a Q ∧ G a) := Fin.cases r (Fin.cases s Fin.elim0)
      exact (ft_holds_mem_l hZF highOrder high (fun i => ct_factor_rep_l hZF (f i)) o 0 1).symm.trans
        ((ct_factor_holds_l hZF lowOrder low highOrder high hω rank carrier full
          (.mem (.bound 0) (.bound 1)) (by simp [Definitional.Formula.FreeClosed]) f o).symm.trans
          (ft_holds_mem_l hZF lowOrder low f o 0 1))

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ γ V W Q P R S : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (upper : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) γ W)
  (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q)
  (full : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
  (lowOrder : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
  (low : Generic_d M Q R Q (fun a => M.mem a Q ∧ G a))
  (highOrder : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (high : Generic_d M P S P G)
local_alias "L" => ft_structure_l (ZFC.models_zf_l hZFC) lowOrder low
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) highOrder high
local_alias "k" => ct_factor_l (ZFC.models_zf_l hZFC) lowOrder low highOrder high

include hω rank upper carrier full lowOrder low highOrder high

/-- 目标中的见证可改用低塔条件上的真实地面函数图。 -/
theorem ct_factor_witness_l {n : Nat} (φ : Formula 0 (n+1)) (closed : φ.FreeClosed)
    (ρ : Env (L) n) (η : Env (N) n) (map : ∀ i, η.bound i = (k) (ρ.bound i))
    (truth : ∃ x, Definitional.Semantics.satisfies Semantics.interpretation (η.push x) φ) :
    ∃ y, Definitional.Semantics.satisfies Semantics.interpretation (η.push ((k) y)) φ := by
  have values : ∀ i, ∃ r : Ft_rep_m I (fun a => M.mem a Q ∧ G a),
      ρ.bound i = ft_class_l Z lowOrder low r := by
    intro i
    induction ρ.bound i using Quotient.inductionOn with
    | h r => exact ⟨r,rfl⟩
  obtain_dep ⟨r,hr⟩ := wt_collect_l values
  let s : Fin n → Ft_rep_m I G := fun i => ct_factor_rep_l Z (r i)
  have img i : η.bound i = ft_class_l Z highOrder high (s i) := (map i).trans (congrArg (k) (hr i))
  obtain ⟨o⟩ := M.nonempty
  have upperTruth := (ft_los_l hZFC hω upper (Ft_carrier_d.refines_l _ full) highOrder high (.existsE φ) closed s η img o).mp truth
  have lowerTruth := (ct_factor_holds_l Z lowOrder low highOrder high hω rank carrier full
    (.existsE φ) closed r o).mpr upperTruth
  obtain_dep ⟨w,hw⟩ := (ft_holds_exists_l Z hZFC φ closed r o).mp lowerTruth
  let t : Fin (n+1) → Ft_rep_m I (fun a => M.mem a Q ∧ G a) := Fin.cases w r
  let u : Fin (n+1) → Ft_rep_m I G := Fin.cases (ct_factor_rep_l Z w) s
  have eq : (fun i => ct_factor_rep_l Z (t i)) = u :=
    funext (Fin.cases (motive := fun i => ct_factor_rep_l Z (t i) = u i) rfl (fun _ => rfl))
  have lifted : Ft_holds_d Z φ u o := by
    rw [← eq]
    exact (ct_factor_holds_l Z lowOrder low highOrder high hω rank carrier full φ closed t o).mp hw
  exact ⟨ft_class_l Z lowOrder low w,
    (ft_los_l hZFC hω upper (Ft_carrier_d.refines_l _ full) highOrder high φ closed u
      (η.push (ft_class_l Z highOrder high (ct_factor_rep_l Z w))) (Fin.cases rfl img) o).mpr lifted⟩

/-- 因子反射与保持全部有限参数纯公式。 -/
theorem ct_factor_elementary_l {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed)
    (ρ : Env (L) n) (η : Env (N) n) (map : ∀ i, η.bound i = (k) (ρ.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at closed
  case truth => exact Iff.rfl
  case falsum => exact Iff.rfl
  case mem x y =>
    cases x with
    | free i => cases closed.1
    | bound i =>
      cases y with
      | free j => cases closed.2
      | bound j =>
        change ft_member_d Z highOrder high (η.bound i) (η.bound j) ↔
          ft_member_d Z lowOrder low (ρ.bound i) (ρ.bound j)
        rw [map i,map j]
        exact ct_factor_member_l Z lowOrder low highOrder high hω rank carrier full (ρ.bound i) (ρ.bound j)
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact not_congr (ih closed ρ η map)
  case conj φ ψ ih jh => exact and_congr (ih closed.1 ρ η map) (jh closed.2 ρ η map)
  case disj φ ψ ih jh => exact or_congr (ih closed.1 ρ η map) (jh closed.2 ρ η map)
  case imp φ ψ ih jh => exact imp_congr (ih closed.1 ρ η map) (jh closed.2 ρ η map)
  case iff φ ψ ih jh => exact iff_congr (ih closed.1 ρ η map) (jh closed.2 ρ η map)
  case existsE φ ih =>
    change (∃ x, Definitional.Semantics.satisfies Semantics.interpretation (η.push x) φ) ↔
      (∃ y, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push y) φ)
    constructor
    · intro truth
      obtain_dep ⟨y,hy⟩ := ct_factor_witness_l hZFC hω rank upper carrier full lowOrder low highOrder high
        φ closed ρ η map truth
      exact ⟨y,(ih closed (ρ.push y) (η.push ((k) y)) (Fin.cases rfl map)).mp hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨(k) y,(ih closed (ρ.push y) (η.push ((k) y)) (Fin.cases rfl map)).mpr hy⟩
  case forallE φ ih =>
    classical
    change (∀ x, Definitional.Semantics.satisfies Semantics.interpretation (η.push x) φ) ↔
      (∀ y, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push y) φ)
    constructor
    · exact fun truth y => (ih closed (ρ.push y) (η.push ((k) y)) (Fin.cases rfl map)).mp (truth _)
    · intro truth
      apply Classical.byContradiction
      intro no
      have ex : ∃ x, ¬ Definitional.Semantics.satisfies Semantics.interpretation (η.push x) φ := by
        apply Classical.byContradiction
        intro none
        exact no (fun x => Classical.byContradiction (fun nx => none ⟨x,nx⟩))
      obtain_dep ⟨y,hy⟩ := ct_factor_witness_l hZFC hω rank upper carrier full lowOrder low highOrder high
        (.neg φ) closed ρ η map ex
      exact hy ((ih closed (ρ.push y) (η.push ((k) y)) (Fin.cases rfl map)).mpr (truth y))

/-- 项目原公式先纯展开，再沿同一实际因子传递。 -/
theorem ct_factor_project_elementary_l {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (L) n) (η : Env (N) n) (map : ∀ i, η.bound i = (k) (ρ.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((ct_factor_elementary_l hZFC hω rank upper carrier full lowOrder low highOrder high
      (source_core_l φ) (source_core_closed_l φ closed) ρ η map).trans (source_core_sat_l φ ρ))

end YesMetaZFC.SetTheory.Stationary
