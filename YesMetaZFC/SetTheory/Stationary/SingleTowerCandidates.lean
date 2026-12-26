import YesMetaZFC.SetTheory.Stationary.SingleTowerProjection
open scoped YesMetaZFC.Tactic.Slim

/-! # 塔像中的自然数、实数前缀和候选编号 -/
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

include ef pi pf nat in
theoremₛ ct_nat_pull_l {k} (sub : M.MemberSubset k ω) (eq : π (j k) = e k)
    {x} (hx : (N).mem x (j k)) :
    ∃ n, M.mem n k ∧ j n = x := by
  have h := (pf _ _).mpr ⟨_,hx,rfl⟩
  rw [eq] at h
  obtain ⟨n,hn,ex⟩ := (ef _ _).mp h
  exact ⟨n,hn,pi ((nat n (sub n hn)).trans ex)⟩

include hw rank carrier ei ef pi pf image fixed nat in
/-- 任一地面的实数或其实数前缀经常值嵌入再坍塌，回到同一张地面图。 -/
theoremₛ ct_digit_word_l {k s} (kw : M.MemberSubset k ω) (ks : π (j k) = e k) (fs : Fn0_d k ω s) : π (j s) = e s := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have jf : Fn0_d (j k) (j ω) (j s) := by
    transferₛ from fs via elem using [Z.1,ZN.1] reading fn0_sat_l
  have f := (fe_fn_image_l ZN.1 ZE.1 π pi pf _ _ _).mp jf
  have g := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp fs
  rw [ks,fixed] at f
  apply f.ext_l ZE.1 g
  intro x xk
  obtain ⟨n,nk,rfl⟩ := (ef _ _).mp xk
  obtain ⟨m,mw,nm⟩ := fs.2.1 n nk
  have edge : Rd_entry_d (j n) (j m) (j s) := by
    transferₛ from nm via elem using [Z.1,ZN.1] reading rd_entry0_sat_l
  have h := (image_entry_iff_l π pi pf (KP.exists_pair kn) ZE.1 _ _ _).mp edge
  rw [nat n (kw n nk),nat m mw] at h
  exact ⟨e m,h,(image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 _ _ _).mp nm⟩

private set_predicate Ct_available_d / ct_available_m (ω D Q T U i k s l) in M :=
  ⟪∃ t n u, Rq_ready_d(ω,D,Q,T,U,i,k,s,t,n,u,l)⟫

private theoremₛ ct_ready_unique_l (z : M.Models ZF) {w D Q T U i k s l t n u t' n' u' L}
    (ok : M.IsOrdinal k) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) i L w)
    (r : Rq_ready_d w D Q T U i k s t n u l) (r' : Rq_ready_d w D Q T U i k s t' n' u' l) :
    t = t' ∧ n = n' ∧ u = u' := by
  obtain ⟨_,tl,m,mk,sn,ft,nu,_⟩ := r
  obtain ⟨_,tl',m',_,sn',ft',nu',_⟩ := r'
  obtain rfl := inj.2 _ _ _ tl tl'
  have fn := fn0_function_l (ZF.modelsKP z) ft
  obtain rfl := fn.2.1.eq z.1 (fn0_function_l (ZF.modelsKP z) ft').2.1
  obtain rfl := sn.predecessor_eq z.1 ((ok.mem mk).mem sn.predecessor_mem) sn'
  exact ⟨rfl,rfl,fn.1.2 _ _ _ nu nu'⟩

variable {β D U L i θ C J Y F : M.Domain}
  (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
  (low : M.mem δ β) (fix : π (j θ) = e θ)

include hw rank carrier image ms ef pi pf nat in
/-- 候选的有限编号落在常值像中。按同一编号回读，候选串、维数和末测度均唯一。 -/
theoremₛ ct_ready_pull_l {Q T k s t' n' u' l'} (kw : M.mem k ω)
    (r : Rq_ready_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j k) (j s) t' n' u' l') :
    ∃ t n u l, j t = t' ∧ j n = n' ∧ j u = u' ∧ j l = l' ∧
      Rq_ready_d ω D Q T U i k s t n u l := by
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have ok := (hw.isOrdinal (ZF.modelsKP Z)).mem kw
  obtain ⟨l,_,rfl⟩ := ct_nat_pull_l zC order generic e ef π pi pf nat
    ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset kw) (nat k kw) r.1
  have h : Ct_available_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j k) (j s) (j l) := ⟨_,_,_,r⟩
  have h₀ : Ct_available_d ω D Q T U i k s l := by
    transferₛ from h via elem using [Z.1,ZN.1] reading ct_available_sat_l
  obtain ⟨t,n,u,ready⟩ := h₀
  have new : Rq_ready_d (j ω) (j D) (j Q) (j T) (j U) (j i) (j k) (j s) (j t) (j n) (j u) (j l) := by
    transferₛ from ready via elem using [Z.1,ZN.1] reading rq_ready_sat_l
  have jk : (N).IsOrdinal (j k) := by
    transferₛ from ok via elem reading Formula.satisfies_isOrdinal_iff
  have inj : (N).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZN)) (j i) (j L) (j ω) := by
    transferₛ from ms.index via elem using [I,(kp_pair_l (ZF.modelsKP ZN)),Z.1,ZN.1]
      reading Formula.satisfies_isInjectionFromTo_iff
  obtain ⟨et,en,eu⟩ := ct_ready_unique_l ZN jk inj new r
  exact ⟨t,n,u,l,et,en,eu,rfl,ready⟩

end YesMetaZFC.SetTheory.Stationary
