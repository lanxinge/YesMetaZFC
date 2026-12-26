import YesMetaZFC.Model.SetTheory.Reflection.LarWitness
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredStart
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix
import YesMetaZFC.Model.Forcing.Ground.BaireReturn
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 带测度吸收的正向见证传递

在升高的模型中取给定泛型下的见证，由齐性取得顶条件的力迫，
再沿两个初等图转到真实返回秩层。参数按原序列逐项使用检查名。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 对称配对名为首项，其余项都是顶条件下的原实参数检查名。 -/
noncomputable def Lw_top_d {n} (φ : Formula 1 (n+2)) (P R σ o : M.Domain) (x : Fin n → M.Domain) : Prop :=
  ∃ t : Fin n → M.Domain, (∀ i, Check_d M o (x i) (t i)) ∧
    Forces_d M P R P (fp_pair_truth_m φ) ⟨Fin.cases σ t, fun _ => σ⟩ o

theoremₛ Lw_top_d.image_l (hM : Extensional M) (hN : Extensional N)
    (e : M.Domain → N.Domain) (elem : Pe_d e) {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    {P R σ o x} (top : Lw_top_d φ P R σ o x) :
    Lw_top_d φ (e P) (e R) (e σ) (e o) (fun i => e (x i)) := by
  obtain ⟨t,ct,forced⟩ := top
  refine ⟨fun i => e (t i),fun i => (em_check_l hM hN e elem).mp (ct i),?_⟩
  let ρ : Env M (n+1) := ⟨Fin.cases σ t,fun _ => σ⟩
  have eq : image_env_l e ρ = (⟨Fin.cases (e σ) (fun i => e (t i)),fun _ => e σ⟩ : Env N (n+1)) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  have moved := (em_forces_l e elem (fp_pair_truth_m φ) (fp_pair_truth_closed_l hc) ρ P R P o).mp forced
  rw [eq] at moved
  exact moved

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hM : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)

/-- 泛型扩张中重新读到的两个参数恰为壳内的实数族和谓词迹。
由层号界把壳内见证送入该扩张，只在末尾才用乘积齐性。 -/
theoremₛ lw_tail_force_l {Ω P γ ℓ c X R H₀ U₂ B₂}
    (hw : M.IsOmega Ω) (height : Oh_bound_d P γ) (γℓ : M.mem γ ℓ)
    (high : M.MemberSubset ℓ X) (ol : M.IsOrdinal ℓ)
    (model : Smem_d I c X R) (tx : M.TransitiveSet X)
    (native : (smdl_structure_l I (R := R) model.1.2.1).Models ZF)
    {d L T b V W κ η} (src : Smem_d I d L T) (tl : M.TransitiveSet L)
    (old : (smdl_structure_l I (R := T) src.1.2.1).Models ZF)
    (tgt : Smem_d I b V W) (rank : V_d I κ V)
    (target : (smdl_structure_l I (R := W) tgt.1.2.1).Models ZF)
    (ret : Smap_d I Ω d b L V η)
    (l : (smdl_structure_l I (R := T) src.1.2.1).Domain → (smdl_structure_l I (R := W) tgt.1.2.1).Domain)
    (pl : Pe_d l) (rl : ∀ a, Rd_entry_d a.val (l a).val η)
    (j : (smdl_structure_l I (R := T) src.1.2.1).Domain → (smdl_structure_l I (R := R) model.1.2.1).Domain)
    (pj : Pe_d j) (fix : ∀ a, (j a).val = a.val)
    {w A Q U D σ μ o : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    (ew : w.val = Ω)
    (clock : (smdl_structure_l I (R := T) src.1.2.1).IsOmega w)
    (fa : (smdl_structure_l I (R := T) src.1.2.1).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP old)) A w μ)
    (prod : Fp_product_d old w A Q U) (name : Rp_lar_d old w A Q U D σ)
    (empty : ∀ y, ¬ (smdl_structure_l I (R := T) src.1.2.1).mem y o)
    (ready : Rp_ready_d old w A Q U D)
    (trace : ∀ z, M.mem z U₂ ↔ M.mem z B₂ ∧ M.mem z (l D).val)
    (generic : Gset_d (j Q).val (j U).val (j Q).val X H₀)
    (same : ∀ r, Rp_bg_d hM model native (j w) (j A) (j U) H₀ r ↔ M.mem r B₂)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    (x : Fin n → (smdl_structure_l I (R := T) src.1.2.1).Domain)
    (data : Lw_local_d P U₂ B₂ φ (fun i => (x i).val)) :
    Lw_top_d φ Q U σ o x := by
  let O := smdl_structure_l I (R := T) src.1.2.1
  let N := smdl_structure_l I (R := R) model.1.2.1
  let H : N.Domain → Prop := fun p => M.mem p.val H₀
  have g : Generic_d N (j Q) (j U) (j Q) H := ((model.generic_code_l I hM.1 tx (ZF.modelsKP native)
    (j Q) (j U) (j Q) H₀).mp generic).2
  let E := extension_l N native (j Q) (j U) (j Q) H
  have product := fp_product_image_l old native j pj prod
  have cond := product.order_l native
  have hE := preserves_zf_l cond native g
  have clock' : N.IsOmega (j w) := by
    transferₛ from clock via pj reading Formula.satisfies_isOmega_iff
  have fa' : Fn0_d (j w) (j μ) (j A) := by
    transferₛ from (fn0_of_function_l (ZF.modelsKP old) fa) via pj using [old.1,native.1] reading fn0_sat_l
  have fn := fn0_function_l (ZF.modelsKP native) fa'
  have empty' : ∀ y, ¬ N.mem y (j o) := by
    transferₛ from empty via pj reading Formula.satisfies_isEmpty_iff
  obtain ⟨ho,upper⟩ := product.empty_top_l native clock' empty'
  obtain ⟨p,hp⟩ := g.inhabited
  have go := g.upward p (j o) hp ho (upper p (g.proper p hp).1)
  obtain ⟨k,checks,_,_⟩ := check_map_l cond native g go
  have ground a := (gval_check_map_l cond native g go k checks a (k a)).mpr rfl
  have named : Rp_lar_d native (j w) (j A) (j Q) (j U) (j D) (j σ) := by
    transferₛ from name via pj using [old,native] reading rp_lar_sat_l
  obtain ⟨r,α,nr,na,key⟩ := name
  have realName := rp_name_image_l old native j pj nr
  have predName : Ap_name_d (j w) (j D) (j Q) (j U) (j r) (j α) := by
    transferₛ from na via pj using [old.1,native.1] reading ap_name_sat_l
  have key' : Nkpair_d N (j Q) (j α) (j r) (j σ) := by
    transferₛ from key via pj using [old.1,native.1] reading nkpair_sat_l
  obtain ⟨B,value,members⟩ := realName.value_l native clock' fn product g
  obtain ⟨D₁,va⟩ := name_value_l (R := j U) (z := j Q) (U := H) predName.1
  have sym := named.sym_l native clock' product
  obtain ⟨K,vk⟩ := name_value_l (R := j U) (z := j Q) (U := H) sym.name
  have pair := nkpair_val_l cond native g key' va value vk
  haveₛ⟨_,f,_,_,fi,ff,fixed,_⟩ := bg_extension_l hM model tx native cond generic
  have fw : f (k (j w)) = Ω := (fixed _ _ (ground _)).trans ((fix w).trans ew)
  have realSet : f B = B₂ := hM.1.eq_of_same_members _ _ (fun r =>
    (realName.background_image_l hM model tx native clock' fn product generic value f fi ff fixed r).trans (same r))
  have functions t (ht : E.mem t B) : Fn0_d (k (j w)) (k (j w)) t :=
    ((members t).mp ht).function_l native clock' fn product g k ground
  have wt : E.TransitiveSet (k (j w)) := fun u hu v hv => (image_member_l f fi ff).mp
    (fw.symm ▸ hw.transitive (ZF.modelsKP hM) (f u) (fw ▸ (image_member_l f fi ff).mpr hu)
      (f v) ((image_member_l f fi ff).mpr hv))
  have full (a : O.Domain) (y : N.Domain) : N.mem y (j a) ↔ ∃ t, O.mem t a ∧ j t = y := by
    constructor
    · intro hy
      have mem := (smem_member_l I model.1 model.2 y (j a)).mp hy
      obtain ⟨v,hv,eq⟩ := (smem_full_l I src tl a y.val).mp (fix a ▸ mem)
      exact ⟨v,hv,Subtype.ext ((fix v).trans eq)⟩
    · rintro ⟨v,hv,rfl⟩
      exact (em_member_l j pj v a).mp hv
  have real (y) (hy : M.mem y (f B)) : Fn0_d w.val w.val y := by
    obtain ⟨z,hz,rfl⟩ := (ff B y).mp hy
    rw [ew,← fw]
    transferₛ from (functions z hz) via [delta0_image_l f fi ff] using [hE.1,hM.1] reading fn0_sat_l
  have sameA : f D₁ = U₂ := hM.1.eq_of_same_members _ _ fun y => by
    have aligned := ap_background_image_l hM src tl tgt rank old target (ew.symm ▸ hw)
      (by rw [ew]; exact ret) l pl rl native (ready r nr) clock (prod.order_l old)
      nr.name na j pj full H₀ g (fun p => by change _ ↔ M.mem (j p).val H₀; rw [fix])
      value va f fi ff (fun p z h => (fixed (j p) z h).trans (fix p)) real y
    rw [realSet] at aligned
    exact aligned.trans (trace y).symm
  have lift (β : M.Domain) (mem : M.mem β P) (ord : M.IsOrdinal β) :
      ∃ t : E.Domain, E.IsOrdinal t ∧ f t = β := by
    let u : N.Domain := ⟨β,by balance [high, ol.transitive, height.bound]⟩
    have fu : f (k u) = β := fixed u (k u) (ground u)
    exact ⟨k u,(image_ordinal_kp_iff_l f fi ff (ZF.modelsKP hE) (ZF.modelsKP hM)).mpr (fu.symm ▸ ord),fu⟩
  obtain ⟨B',space⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP native)) native clock'
  obtain ⟨a,ha⟩ := lar_baire_ne_l native space
  have ne := realName.ground_real_l native clock' fn product g k ground value
    (fn0_of_function_l (ZF.modelsKP native) ((space.2 a).mp ha))
  let y : Fin n → E.Domain := fun i => k (j (x i))
  have sameX : (fun i => f (y i)) = (fun i => (x i).val) :=
    funext fun i => (fixed _ _ (ground _)).trans (fix (x i))
  have truth : Dr_lar_truth_d D₁ B φ y :=
    Lw_local_d.lift_l hM hE f fi ff wt functions ⟨_,ne⟩ lift hc (by rw [sameA,realSet,sameX];exact data)
  -- 任意有限多个检查名均可与同一个配对名共用顶条件。
  obtain ⟨ρ,names,_⟩ := check_env_l old (prod.empty_top_l old clock empty).1 x
  let δ : Env O (n+1) := ⟨Fin.cases σ ρ.bound,fun _ => σ⟩
  let ν : Env E (n+1) := ⟨Fin.cases K y,fun _ => K⟩
  have checked i := (em_check_l old.1 native.1 j pj).mp (names i)
  refine ⟨ρ.bound,names,(em_forces_l j pj _ (fp_pair_truth_closed_l hc) δ Q U Q o).mpr ?_⟩
  apply (sym.top_truth_l native clock' fn.1 product empty' g _ (fp_pair_truth_closed_l hc)
    (image_env_l j δ) (Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨_,checked i⟩)) ν
    (Fin.cases vk (fun i => checks _ _ (checked i)))).mpr
  exact (fp_pair_truth_l (ZF.modelsKP hE) hc pair y).mpr truth

end YesMetaZFC.SetTheory.LargeCardinal
