import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityArchive
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryGroundImage
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR

/-! # 普通可迭代性在共用遗传可数层的背景之间绝对 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (W : N.Models ZF) (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "kq" => ZF.modelsKP W
local notation "I" => kp_pair_l kp
local notation "J" => kp_pair_l kq

/-- 有限程序的整套语法表遗传可数。使用程序字母的实际乘积及每个程序的实际函数图。 -/
theorem co_iter_syntax_hc_l {ω Ω HC P L C : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω HC)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) : M.mem L HC ∧ M.mem C HC := by
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc wΩ
  have pH := ZFC.h_product_l CM hw reg wΩ hc wH wH prod
  have lH := ZFC.h_product_l CM hw reg wΩ hc wH pH ops
  refine ⟨lH,ZFC.h_small_closed_l I CM hw reg wΩ hc ?_ wΩ (scode_countable_l I Z hw codes)⟩
  intro a ha
  obtain ⟨n,F,r,tag,pg,rn⟩ := (codes a).mp ha
  have nΩ := reg.isCardinal.1.transitive ω wΩ n pg.1
  have nh := ZF.h_ordinal_l I Z reg.isLimitOrdinal hc nΩ
  have rh := ZF.h_transitive_l I Z hc n nh r rn
  have fh := ZFC.h_function_l CM hw reg wΩ hc nh ((sfm_letter_function_l kp hw pg prod ops).mono_target_l I
    (ZF.h_transitive_l I Z hc L lH))
  exact ZFC.h_kpair_l CM hw reg wΩ hc tag fh rh

variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
include ei ef

/-- 整份有界档案跨成员满包含双向保持，含所有后继证书及完整下降图。 -/
private theorem co_short_check_image_l (a : Fin 17 → N.Domain) (b : Fin 6 → N.Domain) (z : N.Domain) :
    Co_short_check_d kq a b ↔ Co_short_check_d kp (fun i => e (a i)) (fun i => e (b i)) := by
  let v : Fin 17 → Term (17 + 6) := fun i => .bound (Fin.castAdd 6 i)
  let w : Fin 6 → Term (17 + 6) := fun i => .bound (Fin.natAdd 17 i)
  let ρ : Env N (17 + 6) := ⟨Fin.addCases (motive := fun _ => N.Domain) a b,fun _ => z⟩
  have left : Formula.satisfies ρ (co_short_check_m v w) ↔ Co_short_check_d kq a b := by
    simpa [ρ,v,w] using (co_short_check_sat_l kq ρ v w)
  have right : Formula.satisfies (image_env_l e ρ) (co_short_check_m v w) ↔
      Co_short_check_d kp (fun i => e (a i)) (fun i => e (b i)) := by
    simpa [image_env_l,ρ,v,w] using (co_short_check_sat_l kp (image_env_l e ρ) v w)
  exact left.symm.trans ((delta0_image_l e ei ef (co_short_check_delta_l v w) ρ).trans right)

/-- 外层可迭代性向内保持。较小背景的每份原历史都随实际超幂与入腿一起送到外层。 -/
theorem co_iterable_reflect_l {ω Ω z c X R κ U : N.Domain}
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (src : Smdl_d J c X R)
    (kx : (smdl_structure_l J (R := R) src.2.1).Models KP)
    (it : Co_iterable_d Z (e ω) (e Ω) (e z) (e c) (e κ) (e U)) :
    Co_iterable_d W ω Ω z c κ U := by
  intro α T Q G H bound diag lin root steps limits i b B S ib dst
  obtain ⟨diag',lin',steps',lim'⟩ := il_iteration_image_l W Z e ei ef hw hw' diag lin root src kx.1 steps limits
  have bound' t (tα : M.mem t (e α)) : t = e Ω ∨ M.mem t (e Ω) := by
    obtain ⟨j,jα,rfl⟩ := (ef α t).mp tα
    exact (bound j jα).imp (congrArg e) ((image_member_l e ei ef).mpr)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair kq) Z.1
  have good := it (e α) (e T) (e Q) (e G) (e H) bound' diag' lin' ((entry z c Q).mp root) steps' lim'
    (e i) (e b) (e B) (e S) ((entry i b Q).mp ib) (image_smdl_l e ei ef kq kp dst)
  obtain ⟨f,_,_,_,rel⟩ := image_smdl_iso_l e ei ef kq kp dst
  exact Subrelation.wf (fun h => (rel _ _).mp h) (InvImage.wf f good)

/-- 母模型中的可数坏前缀经共同 HC 和有界档案送回内模型，因而反证绝对性。 -/
theorem co_iterable_absolute_l {ω Ω z c X R κ U : N.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (hΩ : M.IsHartogsNumber I (e Ω) (e ω))
    (cover : ∀ x, Hmem_d I (e Ω) x → ∃ a, e a = x)
    (zero : ∀ a, ¬ N.mem a z) (src : Smdl_d J c X R) (tr : N.TransitiveSet X)
    (count : N.CardinalLessOrEqual J X ω) (κX : N.mem κ X) (UX : N.mem U X)
    (kx : (smdl_structure_l J (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I (e ω) (e X) (e R)) (un : Sc_uniform_d I (e ω) (e X) (e R) (e κ)) :
    Co_iterable_d W ω Ω z c κ U ↔ Co_iterable_d Z (e ω) (e Ω) (e z) (e c) (e κ) (e U) := by
  refine ⟨?_,co_iterable_reflect_l W CM e ei ef hw hw' src kx⟩
  intro it
  apply Classical.byContradiction
  intro no
  have noelem a (az : M.mem a (e z)) : False := by
    obtain ⟨b,bz,_⟩ := (ef z a).mp az
    exact zero b bz
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have bad := (co_short_bad_iff_l CM wf hw' noelem hΩ).mpr no
  let src' := image_smdl_l e ei ef kq kp src
  have kx' : (smdl_structure_l I (R := e R) src'.2.1).Models KP := image_smdl_models_l e ei ef kq kp src kx
  obtain ⟨n,num⟩ := count
  have cnt : M.CardinalLessOrEqual I (e X) (e ω) :=
    ⟨e n,image_injection_l (hEN := Z.1) (hPN := KP.exists_pair kp) e ei ef num⟩
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kq ω ω
  obtain ⟨L,letters⟩ := KP.kprod_exists_l kq ω P
  obtain ⟨C,code⟩ := scode_exists_l J W hw
  have move {A B D : N.Domain} (h : N.IsCartesianProduct J A B D) :=
    image_product_l (hEM := W.1) (hPM := KP.exists_pair kq) (hEN := Z.1) (hPN := KP.exists_pair kp) e ei ef h
  have code' := Internal.image_scode_l e ei ef W Z hw hw' code
  obtain ⟨F,id⟩ := ZF.exists_identityBijection Z I (e ω)
  have wΩ := (hΩ.2 (e ω) (hw'.isOrdinal kp)).mpr ⟨F,id.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw' ⟨ZF.omega_cardinal_l I Z hw',F,id.1⟩ hΩ
  obtain ⟨HC,hc⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain ⟨LH,CH⟩ := co_iter_syntax_hc_l CM hw' reg wΩ hc (move prod) (move letters) code'
  obtain ⟨α,T,Q,G,H,i,b,B,S,f,a,aΩ,check,small,smallA⟩ :=
    co_short_archive_hc_l CM hw' hΩ hc noelem src' (image_transitive_l e ef tr) cnt
      (mem.mpr κX) (mem.mpr UX) kx' th un (move prod) (move letters) code' LH CH bad
  obtain ⟨w,read⟩ := Classical.axiomOfChoice (fun j : Fin 10 => cover _ ((hc _).mp (small j)))
  obtain ⟨d,readA⟩ := Classical.axiomOfChoice (fun j => cover (a j) ((hc _).mp (smallA j)))
  let cols : Fin 17 → N.Domain := fun j =>
    [ω,L,C,w 0,w 1,w 2,w 3,z,κ,U,w 4,w 5,w 6,w 7,w 8,w 9,c].get j
  have eq : (fun j => e (cols j)) = (fun j => [e ω,e L,e C,α,T,Q,G,e z,e κ,e U,H,i,b,B,S,f,e c].get j) := by
    funext j
    change e ([ω,L,C,w 0,w 1,w 2,w 3,z,κ,U,w 4,w 5,w 6,w 7,w 8,w 9,c].get j) = _
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases (read 0)
      (Fin.cases (read 1) (Fin.cases (read 2) (Fin.cases (read 3) ?_)))))) j
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases (read 4)
      (Fin.cases (read 5) (Fin.cases (read 6) (Fin.cases (read 7) ?_))))))
    exact Fin.cases (read 8) (Fin.cases (read 9) (Fin.cases rfl (fun j => j.elim0)))
  have inner : Co_short_check_d kq cols d :=
    (co_short_check_image_l W CM e ei ef cols d z).mpr (by rw [eq,funext readA]; exact check)
  obtain ⟨hist,_,root,entry,md,desc⟩ := inner
  have mdl := (smdl0_iff_l kq).mp md
  obtain ⟨diagram,lin,steps,limits⟩ :=
    Il_history0_d.read_l W hw root src kx prod letters code hist
  have smallα : N.mem (w 0) Ω := mem.mp (read 0 ▸ aΩ)
  have oΩ := image_ordinal_reflect_l e ei ef Z.1 hΩ.1
  have bound t (tα : N.mem t (w 0)) : t = Ω ∨ N.mem t Ω := .inr (oΩ.transitive _ smallα _ tα)
  exact il_descent_not_wf_l W hw mdl desc (it _ _ _ _ _ bound diagram lin root steps limits _ _ _ _ entry mdl)

section
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "L" => InnerModel.Relative.lr_model_l (ZFC.models_zf_l CM)
local notation "W₀" => InnerModel.Relative.lr_model_zf_l (ZFC.models_zf_l CM)
local notation "J₀" => kp_pair_l (ZF.modelsKP W₀)

omit ei ef in
/-- 同一第一不可数序数上的普通可迭代性在母背景与实际 L(ℝ) 中一致。
    根所需的分离运算和统一化只在外层验证一次。 -/
theorem co_iterable_lr_l {ω Ω : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Ω ω) :
    ∃ w k : (L).Domain, w.val = ω ∧ k.val = Ω ∧ (L).IsOmega w ∧ (L).IsHartogsNumber J₀ k w ∧
      ∀ {z c X R κ U : (L).Domain},
      (∀ a, ¬ (L).mem a z) → (src : Smdl_d J₀ c X R) → (L).TransitiveSet X →
      (L).CardinalLessOrEqual J₀ X w → (L).mem κ X → (L).mem U X →
      (smdl_structure_l J₀ (R := R) src.2.1).Models KP →
      Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X.val R.val →
      Sc_uniform_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X.val R.val κ.val →
      (Co_iterable_d W₀ w k z c κ U ↔ Co_iterable_d (ZFC.models_zf_l CM) ω Ω z.val c.val κ.val U.val) := by
  let ambient := ZFC.models_zf_l CM
  obtain ⟨w,k,ew,ek,ow,ok,hc⟩ := lr_hc_agreement_l ambient hw hΩ
  refine ⟨w,k,ew,ek,ow,ok,?_⟩
  intro z c X R κ U zero src tr count κX UX hkp th un
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  change e w = ω at ew
  change e k = Ω at ek
  have b := co_iterable_absolute_l W₀ CM e ei (lr_inclusion_full_l ambient) wf ow (ew.symm ▸ hw)
    (ew.symm ▸ ek.symm ▸ hΩ) (fun x hx => by
      have h : Hmem_d (kp_pair_l (ZF.modelsKP ambient)) Ω x := ek ▸ hx
      exact ((hc x).mp h).imp fun _ hy => hy.1)
    zero src tr count κX UX hkp (ew.symm ▸ th) (ew.symm ▸ un)
  rw [ew,ek] at b
  exact b

end

end YesMetaZFC.SetTheory.Pmax
