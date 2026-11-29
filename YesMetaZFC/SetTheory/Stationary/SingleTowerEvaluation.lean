import YesMetaZFC.SetTheory.Stationary.SingleTowerNames
import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence

/-! # 同一低秩种子对原始商代表的实际求值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

def Ct_fetch_d (s f x : M.Domain) : Prop := ∃ a u t,
  (∀ i, M.mem i a ↔ ∃ y, Rd_entry_d i y f) ∧ M.IsUnionOf u a ∧ Sp_inter_d u s t ∧ Rd_entry_d t x f

section
variable (z : M.Models ZF)

set_predicate existing Ct_fetch_d / ct_fetch_m (s f x) in M using z, z.1, (kp_pair_l (ZF.modelsKP z)) :=
  ⟪∃ a u t,
    Formula.satisfies_isDomain_iff(a, f) ∧ Formula.satisfies_isUnion_iff(u, a) ∧
    Sp_inter_d(u, s, t) ∧ rd_entry0_sat_l(t, x, f)⟫

end

/-- 固定种子和函数图后，交迹求值唯一。 -/
theorem Ct_fetch_d.unique_l (z : M.Models ZF) {s f x y : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP z)) f) (hx : Ct_fetch_d s f x) (hy : Ct_fetch_d s f y) : x = y := by
  obtain ⟨a,u,t,dom,union,cap,tx⟩ := hx
  obtain ⟨b,v,w,dom',union',cap',wy⟩ := hy
  have ab := z.1.eq_of_same_members a b (fun i => (dom i).trans (dom' i).symm)
  subst b
  obtain rfl := union.eq z.1 union'
  obtain rfl := cap.unique_l z.1 cap'
  exact fn.2 t x y tx wy

variable (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 原始商内，用同一个 (J``K) 和函数图的常值像读取该代表的实际商值。
    只要求代表的定义域条件低于 K，值域可以远高于塔高。 -/
theorem ct_seed_fetch_l {ω δ V P R κ K : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (s : Ft_rep_m I G) (seed : Ft_seed_d I K s)
    (rankK : V_d I κ K) (r : Ft_rep_m I G) (low : M.mem r.condition K) :
    let N := ft_structure_l Z order generic
    let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
    ∀ f : N.Domain, Ft_image_d Z order generic r.graph f →
      N.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) f ∧
      Ct_fetch_d (M := N) (ft_class_l Z order generic s) f (ft_class_l Z order generic r) := by
  let A := Ct_carrier_d.refines_l I carrier
  let N := ft_structure_l Z order generic
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank A order generic)
  let J := kp_pair_l (ZF.modelsKP ZN)
  dsimp only
  intro f fi
  obtain ⟨a,ia⟩ := ft_image_total_l Z order generic r.condition
  obtain ⟨U,iU⟩ := ft_image_total_l Z order generic r.support
  let σ : Env M 3 := ⟨Fin.cases r.graph (Fin.cases r.condition (fun _ => r.support)),fun _ => ω⟩
  let ρ : Env N 3 := ⟨Fin.cases f (Fin.cases a (fun _ => U)),fun _ => f⟩
  let ψ : Formula 1 3 := .conj (Formula.isFunction kpair_convention_l (.bound 0))
    (.conj (Formula.isDomain kpair_convention_l (.bound 1) (.bound 0)) (Formula.isUnion (.bound 2) (.bound 1)))
  have closed : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed]
  have ground : Formula.satisfies σ ψ := by
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_isFunction_iff I Z.1,
      Formula.satisfies_isDomain_iff I,Formula.satisfies_isUnion_iff]
    exact ⟨r.function,r.domain,r.union⟩
  have move := (ft_project_elementary_l zC hw rank A order generic ψ closed σ ρ
    (Fin.cases fi (Fin.cases ia (fun _ => iU)))).mpr ground
  have spec : N.IsSetFunction J f ∧ (∀ i, N.mem i a ↔ ∃ y, Rd_entry_d i y f) ∧ N.IsUnionOf U a := by
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_isFunction_iff J ZN.1,
      Formula.satisfies_isDomain_iff J,Formula.satisfies_isUnion_iff] at move
    exact move
  obtain ⟨t,rt,_,tr⟩ := ft_seed_rep_l I Z r.generic r.union (fun _ h => h)
  have S_K : M.MemberSubset r.support K := (v_transitive_l I rankK) r.support (ft_support_rank_l I Z rankK low r.union)
  have ne p (gp : G p) : ∃ q, M.mem q p := by
    obtain ⟨_,_,_,_,h⟩ := A.valid p (generic.proper p gp).1
    exact h.2.2.1
  have intersection : Sp_inter_d (M := N) U (ft_class_l Z order generic s) (ft_class_l Z order generic t) := by
    intro q
    have exactS := ft_seed_refine_exact_l zC hw rank order generic A seed q
    have exactT := ft_seed_refine_exact_l zC hw rank order generic A tr q
    constructor
    · intro h
      obtain ⟨x,hx,ix⟩ := exactT.mp h
      exact ⟨exactS.mpr ⟨x,S_K x hx,ix⟩,(ft_image_member_l Z order generic ne ix iU).mpr hx⟩
    · rintro ⟨hs,hU⟩
      obtain ⟨x,_,ix⟩ := exactS.mp hs
      exact exactT.mpr ⟨x,(ft_image_member_l Z order generic ne ix iU).mp hU,ix⟩
  obtain ⟨p,pr,constant⟩ := ft_const_on_rep_l Z r.generic r.union r.graph
  have pf := (ft_image_eq_l Z order generic ne (show Ft_image_d Z order generic r.graph _ from ⟨p,constant,rfl⟩) fi).mpr rfl
  let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  let e : Env N 3 := ⟨Fin.cases (ft_class_l Z order generic t) (Fin.cases (ft_class_l Z order generic r)
    (fun _ => ft_class_l Z order generic p)),fun _ => f⟩
  let v : Fin 3 → Ft_rep_m I G := Fin.cases t (Fin.cases r (fun _ => p))
  have bt : Ft_le_d r.condition t.condition := rt.symm ▸ ft_le_refl_l r.union
  have bp : Ft_le_d r.condition p.condition := pr.symm ▸ ft_le_refl_l r.union
  have holds : Ft_holds_d Z (source_core_l φ) v ω := by
    refine ⟨r.condition,r.generic,Fin.cases bt (Fin.cases (ft_le_refl_l r.union) (fun _ => bp)),fun q hq => ?_⟩
    obtain ⟨x,qx⟩ := (r.domain q).mp hq
    have trace : Sp_inter_d r.support q q := fun x => ⟨fun h => ⟨h,(r.union x).mpr ⟨q,hq,h⟩⟩,And.left⟩
    let w : Fin 3 → M.Domain := Fin.cases q (Fin.cases x (fun _ => r.graph))
    refine ⟨w,Fin.cases ((tr.eval_l I Z.1 bt hq q).mpr trace)
      (Fin.cases ((r.eval_at_l I Z.1 hq).mpr qx) (fun _ => constant.eval_l Z bp hq)),?_⟩
    exact (source_core_sat_l φ _).mpr ((rd_entry0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr qx)
  have sat := (ft_los_l zC hw rank A order generic _
    (source_core_closed_l φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)) v e
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) ω).mpr holds
  have edge := (rd_entry0_sat_l ZN.1 e (.bound 0) (.bound 1) (.bound 2)).mp ((source_core_sat_l φ e).mp sat)
  exact ⟨spec.1,a,U,ft_class_l Z order generic t,spec.2.1,spec.2.2,intersection,pf ▸ edge⟩

end YesMetaZFC.SetTheory.Stationary
