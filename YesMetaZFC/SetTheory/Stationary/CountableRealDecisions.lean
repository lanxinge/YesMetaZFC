import YesMetaZFC.SetTheory.Stationary.CountableRankOmega
import YesMetaZFC.SetTheory.Stationary.FullTowerValue

/-! # 低塔代表的实数逐坐标决定 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

def Ct_real_dec_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {G : M.Domain → Prop}
    (r : Ft_rep_m I G) (i j c : M.Domain) : Prop :=
  Ft_le_d (M := M) c r.condition ∧ ∀ z, M.mem z c → ∃ x, Ft_eval_d I r z x ∧ Rd_entry_d i j x

section
variable (z : M.Models ZF)

set_predicate ct_real_dec_native_d / ct_real_dec_m (a U f i j c) in M using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies ct_real_dec_native_sat_l :=
  ⟪Ft_le_d(c, a) ∧ (∀ z ∈ c, ∃ x,
    ft_eval_sat_l(U, f, z, x) ∧ rd_entry0_sat_l(i, j, x))⟫

end

theorem ct_real_dec_sat_l (z : M.Models ZF) {G : M.Domain → Prop} {d} (σ : Env M d)
    (a U f i j c : Term d) (r : Ft_rep_m (kp_pair_l (ZF.modelsKP z)) G)
    (ha : a.eval σ = r.condition) (hU : U.eval σ = r.support) (hf : f.eval σ = r.graph) :
    Formula.satisfies σ (ct_real_dec_m a U f i j c) ↔ Ct_real_dec_d (kp_pair_l (ZF.modelsKP z)) r (i.eval σ) (j.eval σ) (c.eval σ) := by
  simp only [ct_real_dec_m,Ct_real_dec_d,Ft_eval_d,Formula.satisfies_conj_iff,ft_le_sat_l,
    Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,ft_eval_sat_l (kp_pair_l (ZF.modelsKP z)),
    rd_entry0_sat_l z.1,Definitional.Term.eval_weaken,ha,hU,hf]
  rfl

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "N₁" => ft_structure_l (ZFC.models_zf_l hZFC) h.order h.generic
local notation "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)

/-- 坍塌中一条实数边成立，当且仅当某个低塔泛型加强逐点见证该边。 -/
theorem cr_rank_coordinate_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ x y, E.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (s : Cr_stage_m Z ω η) (r : Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a))
    {x : E.Domain} (rx : Cr_rank_copy_d hZFC h e q j F
      (cr_stage_map_l hZFC h s (ft_class_l Z s.order (h.low_generic_l hZFC s) r)) x) :
    ∀ i j, M.mem i ω → M.mem j ω → (Rd_entry_d (e i) (e j) x ↔
      ∃ a, (M.mem a s.conditions ∧ G a) ∧ Ct_real_dec_d I r i j a) := by
  let g := h.low_generic_l hZFC s
  let p := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r)
  have fix := cr_rank_omega_point_l hZFC h hE e inj full lim above quot ib tb td rel
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨p,(rel.left _).mpr ⟨_,rx⟩⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x,(rel.right _).mpr ⟨_,rx⟩⟩⟩
  intro i j hi hj
  obtain ⟨r₀,h₀,c₀⟩ := ft_const_on_rep_l Z (G := fun a => M.mem a s.conditions ∧ G a) r.generic r.union i
  obtain ⟨r₁,h₁,c₁⟩ := ft_const_on_rep_l Z (G := fun a => M.mem a s.conditions ∧ G a) r.generic r.union j
  let p₀ := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r₀)
  let p₁ := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r₁)
  have image (i : M.Domain) (t : Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a)) (c : Ft_const_d I i t) :
      Cr_image_d hZFC h i (cr_stage_map_l hZFC h s (ft_class_l Z s.order g t)) := by
    change Ft_image_d Z h.order h.generic i ((k) _)
    rw [cr_stage_high_l]
    exact ct_factor_image_l Z s.order g h.order h.generic ⟨t,c,rfl⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Env (N) 3 := ⟨Fin.cases p₀ (Fin.cases p₁ (fun _ => p)),fun _ => p⟩
  let τ : Env E 3 := ⟨Fin.cases (e i) (Fin.cases (e j) (fun _ => x)),fun _ => x⟩
  let ν : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun _ => (k) p⟩
  let v : Fin 3 → Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a) := Fin.cases r₀ (Fin.cases r₁ (fun _ => r))
  let u : Formula 0 3 := source_core_l φ
  have hcl : u.FreeClosed := source_core_closed_l φ cl
  have values i : ν.bound i = ft_class_l Z h.order h.generic (ct_factor_rep_l Z (v i)) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r₀)
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r₁)
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r)
  have move := (rel.delta_l hZFC h tb td nb nd φ cl (rd_entry0_delta_l ..) σ τ
    (Fin.cases (fix i p₀ hi (image i r₀ c₀)) (Fin.cases (fix j p₁ hj (image j r₁ c₁)) (fun _ => rx)))).symm
  have holds := (ft_los_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic u hcl
      (fun i => ct_factor_rep_l Z (v i)) ν values ω).trans
    (ct_factor_holds_l Z s.order g h.order h.generic h.omega s.rank s.carrier h.carrier u hcl v ω).symm
  refine ((rd_entry0_sat_l hE.1 τ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (move.trans ((cr_project_elementary_l hZFC h φ cl σ ν (fun _ => rfl)).symm.trans
      ((source_core_sat_l φ ν).symm.trans holds)))).trans ?_
  constructor
  · rintro ⟨a,ga,hc,truth⟩
    refine ⟨a,ga,hc 2,fun z hz => ?_⟩
    obtain ⟨y,hy,read⟩ := truth z hz
    have e₀ := r₀.eval_unique_l I Z.1 (hy 0) (c₀.eval_l Z (hc 0) hz)
    have e₁ := r₁.eval_unique_l I Z.1 (hy 1) (c₁.eval_l Z (hc 1) hz)
    let ξ : Env M 3 := ⟨y,fun _ => ω⟩
    have edge := (rd_entry0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)).mp ((source_core_sat_l φ ξ).mp read)
    exact ⟨y 2,hy 2,e₀ ▸ e₁ ▸ edge⟩
  · rintro ⟨a,ga,ha,truth⟩
    have ha₀ : Ft_le_d (M := M) a r₀.condition := h₀.symm ▸ ha
    have ha₁ : Ft_le_d (M := M) a r₁.condition := h₁.symm ▸ ha
    refine ⟨a,ga,Fin.cases ha₀ (Fin.cases ha₁ (fun _ => ha)),fun z hz => ?_⟩
    obtain ⟨y,hy,edge⟩ := truth z hz
    let w : Fin 3 → M.Domain := Fin.cases i (Fin.cases j (fun _ => y))
    let ξ : Env M 3 := ⟨w,fun _ => ω⟩
    exact ⟨w,Fin.cases (c₀.eval_l Z ha₀ hz) (Fin.cases (c₁.eval_l Z ha₁ hz) (fun _ => hy)),
      (source_core_sat_l φ ξ).mpr ((rd_entry0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)).mpr edge)⟩

end YesMetaZFC.SetTheory.Stationary
