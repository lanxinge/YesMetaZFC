import YesMetaZFC.SetTheory.Stationary.SingleTowerCandidates
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限节点中全部商标签检验的双向绝对性 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
variable (fixed : π (j ω) = e ω) (nat : ∀ n, M.mem n ω → π (j n) = e n)
variable {β D U L i θ C J Y F : M.Domain}
  (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
  (low : M.mem δ β) (fix : π (j θ) = e θ)

private set_predicate Ct_labels_d / ct_labels_m (U J θ) in M :=
  ⟪∀ u ∈ U, ∀ a ∈ θ, Rq_label_bound_d(J,u,a)⟫

include ms in
private theoremₛ ct_labels_l : Ct_labels_d U J θ := by
  intro u hu a ha
  obtain ⟨c,_,uc⟩ := ms.charts.function.2.1 u hu
  obtain ⟨_,X,A,α,q,_,code,_,uu,h⟩ := ms.charts.row u c uc
  have eq := (ct_chart_exact_l zC ms uc code uu h).1
  exact ⟨c,X,A,α,q,uc,code,eq.symm ▸ ha⟩

include hw woodin rank carrier ei ef ground pi pf copies image ms low fix nat in
theoremₛ ct_checks_l {Q T s k f g} (kw : M.mem k ω)
    (ff : Fn0_d k θ f) (gf : Fn0_d (j k) (j θ) g) (eq : e f = π g) :
    Rq_checks_d ω D Q T U i θ J k s f ↔
      Rq_checks_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j θ) (j J) (j k) (j s) g := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have bounds := ct_labels_l zC ms
  have bounds' : Ct_labels_d (j U) (j J) (j θ) := by
    transferₛ from bounds via elem using [Z.1,ZN.1] reading ct_labels_sat_l
  have move {t n u l} (h : Rq_ready_d ω D Q T U i k s t n u l) :
      Rq_ready_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j k) (j s) (j t) (j n) (j u) (j l) := by
    transferₛ from h via elem using [Z.1,ZN.1] reading rq_ready_sat_l
  have link {l a b} (la : Rd_entry_d l a f) (lb : Rd_entry_d (j l) b g) : e a = π b := by
    have efun := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp ff
    have ea := (image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 _ _ _).mp la
    have pb := (image_entry_iff_l π pi pf (KP.exists_pair kn) ZE.1 _ _ _).mp lb
    rw [nat l ((hw.isOrdinal kp).transitive k kw l (ff.bound_l la).1),← eq] at pb
    exact (fn0_function_l (ZF.modelsKP ZE) efun).1.2 _ _ _ ea pb
  have step {t t' n m u v l l' a b a' b'} (r : Rq_ready_d ω D Q T U i k s t n u l)
      (r' : Rq_ready_d ω D Q T U i k s t' m v l') (succ : M.SuccessorOf m n) (sub : M.MemberSubset t t')
      (la : Rd_entry_d l a f) (lb : Rd_entry_d l' b f)
      (la' : Rd_entry_d (j l) a' g) (lb' : Rd_entry_d (j l') b' g) :
      Rq_label_step_d θ J u v a b ↔ Rq_label_step_d (j θ) (j J) (j u) (j v) a' b' := by
    obtain ⟨_,_,_,_,_,_,nu,_⟩ := r
    obtain ⟨_,_,_,_,_,ft,mv,cand⟩ := r'
    have nu' : Rd_entry_d n u t' := nu.elim fun p h => ⟨p,h.1,sub p h.2⟩
    exact ct_label_step_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image ms low fix
      cand ft nu' mv (fun x hx => (succ x).mpr (.inl hx)) (ff.bound_l la).2 (link la la') (link lb lb')
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro t n u l ⟨_,_,_,_,_,ft,nu,_⟩ a la
      exact bounds' u (ft.bound_l nu).2 a (gf.bound_l la).2
    · intro t t' n m u v l l' r r' succ sub a' b' la' lb'
      obtain ⟨t,n,u,l,rfl,rfl,rfl,rfl,h₀⟩ :=
        ct_ready_pull_l zC hw rank carrier order generic e ef π pi pf image nat ms kw r
      obtain ⟨t',m,v,l',rfl,rfl,rfl,rfl,h₁⟩ :=
        ct_ready_pull_l zC hw rank carrier order generic e ef π pi pf image nat ms kw r'
      have mn : M.SuccessorOf m n := by
        transferₛ from succ via elem reading Formula.satisfies_isSuccessor_iff
      have tt : M.MemberSubset t t' := by
        transferₛ from sub via elem reading Formula.satisfies_subset_iff
      obtain ⟨a,_,la⟩ := ff.2.1 l h₀.1
      obtain ⟨b,_,lb⟩ := ff.2.1 l' h₁.1
      exact (step h₀ h₁ mn tt la lb la' lb').mp (h.2 _ _ _ _ _ _ _ _ h₀ h₁ mn tt _ _ la lb)
  · intro h
    refine ⟨?_,?_⟩
    · rintro t n u l ⟨_,_,_,_,_,ft,nu,_⟩ a la
      exact bounds u (ft.bound_l nu).2 a (ff.bound_l la).2
    · intro t t' n m u v l l' r r' succ sub a b la lb
      have mn : (N).SuccessorOf (j m) (j n) := by
        transferₛ from succ via elem reading Formula.satisfies_isSuccessor_iff
      have tt : (N).MemberSubset (j t) (j t') := by
        transferₛ from sub via elem reading Formula.satisfies_subset_iff
      obtain ⟨a',_,la'⟩ := gf.2.1 _ (move r).1
      obtain ⟨b',_,lb'⟩ := gf.2.1 _ (move r').1
      exact (step r r' succ sub la lb la' lb').mpr (h.2 _ _ _ _ _ _ _ _
        (move r) (move r') mn tt _ _ la' lb')

end YesMetaZFC.SetTheory.Stationary
