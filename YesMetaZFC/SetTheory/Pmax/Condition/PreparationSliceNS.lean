import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSliceForce
import YesMetaZFC.SetTheory.Ideal.ProperStationary
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.Model.Forcing.Proper.Preservation.Countable

/-! # 遗传片段扩张中旧非平稳理想的精确迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 只在地面幂集的旧对象上比较旧 NS 和扩张重新计算的平稳性。 -/
set_predicate Co_old_ns_d / co_old_ns_m (κ P J) in M :=
  ⟪∀ A ∈ P, A ∈ J ↔ ¬ Oc_stationary_d(κ,A)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 保持第一不可数序数与旧平稳性的扩张，在遗传片段中也正确计算两者。
    旧零集的原 club 有片段名称，
    原平稳集则在整个背景扩张中与每个片段 club 相交。 -/
theorem co_slice_preservation_l {ω κ χ H c S B R z b P J : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (lim : M.IsLimitOrdinal χ) (wχ : M.mem ω χ)
    (hH : H_d I χ H) (src : Smem_d I c H S) (wH : M.mem ω H) (kH : M.mem κ H) (bH : M.mem B H)
    (power : M.IsPowerSetOf P κ) (ns : Ns_ideal_d κ J)
    (O : Cond_order_d M B R z) {G : M.Domain → Prop}
    (g : Generic_d M B R z G) (bg : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R z G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R z G s (e a))
    (preserved : let E := extension_l M Z B R z G
      E.IsOmega (e ω) ∧
      E.IsHartogsNumber (kpair_interpretation_l E (extension_ext_l O Z g) (internal_pair_l O Z g)) (e κ) (e ω) ∧
      ∀ A, Oc_stationary_d κ A → Oc_stationary_d (e κ) (e A))
    {Y : (extension_l M Z B R z G).Domain}
    (get : ∀ y, (extension_l M Z B R z G).mem y Y ↔ Ng_mem_d M B R z G H y)
    (ny : Nonempty {y // (extension_l M Z B R z G).mem y Y})
    (a w p j : (rt_model_l Y ny).Domain) (ha : a.val = e κ) (hw' : w.val = e ω)
    (hp : p.val = e P) (hj : j.val = e J) :
    (rt_model_l Y ny).IsOmega w ∧
    Formula.satisfies (⟨Fin.cases a (fun _ => w),fun _ => a⟩ : Env (rt_model_l Y ny) 2)
      (hartogs_m kpair_convention_l (.bound 0) (.bound 1)) ∧ Co_old_ns_d a p j := by
  let E := extension_l M Z B R z G
  let F := rt_model_l (M := E) Y ny
  let L := smdl_structure_l I (R := S) src.1.2.1
  have tr := ZF.h_transitive_l I Z hH
  have trY := ng_transitive_l O Z g tr get
  have bB := (g.proper b bg).1
  let q : L.Domain := ⟨B,bH⟩
  let r : L.Domain := ⟨b,tr B bH b bB⟩
  have ground x (xH : M.mem x H) : E.mem (e x) Y := by
    obtain ⟨t,_,ck,_⟩ := co_slice_check_l CM hw lim wχ hH src (B := q) (b := r) bB ⟨x,xH⟩
    exact (get _).mpr ⟨t.val,t.property,ev x t.val ck⟩
  let k : F.Domain → E.Domain := Subtype.val
  have ki : Function.Injective k := fun _ _ h => Subtype.ext h
  have kf (x : F.Domain) y : E.mem y (k x) ↔ ∃ v, F.mem v x ∧ k v = y :=
    ⟨fun h => ⟨⟨y,trY x.val x.property y h⟩,h,rfl⟩,fun ⟨v,h,eq⟩ => eq ▸ h⟩
  have club (D : F.Domain) : Oc_club_d (e κ) D.val ↔ Oc_club_d a D :=
    ha ▸ oc_club_transfer_l k ki kf a D
  have em {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have hE := preserves_zf_l O Z g
  obtain ⟨omegaE,actual,stationary⟩ := preserved
  refine ⟨rt_omega_l trY ny hE.1 w (hw'.symm ▸ omegaE),?_⟩
  constructor
  · let ρ : Env F 2 := ⟨Fin.cases a (fun _ => w),fun _ => a⟩
    change Formula.satisfies ρ _
    simp only [hartogs_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,
      Formula.cardinalLessOrEqual,Formula.satisfies_exists_iff,
      rt_injection_formula_l trY ny hE.1 (internal_pair_l O Z g),Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    refine ⟨rt_ordinal_l trY ny a (ha.symm ▸ actual.1),fun x ox => ?_⟩
    change E.mem x.val a.val ↔ ∃ f : F.Domain, E.IsSetInjectionFromTo _ f.val x.val w.val
    rw [ha,hw']
    have ox' := (rt_ordinal_iff_l trY ny (ZF.modelsKP hE) x).mp ox
    refine ⟨fun xa => ?_,fun ⟨f,ff⟩ => (actual.2 x.val ox').mpr ⟨f.val,ff⟩⟩
    obtain ⟨α,ακ,eq⟩ := (ef κ x.val).mp xa
    obtain ⟨f,ff⟩ := (hκ.2 α (hκ.1.mem ακ)).mp ακ
    obtain ⟨T,prod⟩ := ZF.exists_cartesianProduct Z I α ω
    have tH := ZF.h_product_limit_l Z hw lim wχ hH (tr κ kH α ακ) wH prod
    have fH := ZF.h_subsets_l I Z lim hH tH f (fun u hu => (prod u).mpr ((fn0_of_function_l (ZF.modelsKP Z) ff.1).1 u hu))
    exact ⟨⟨e f,ground f fH⟩,eq ▸ image_injection_l e ei ef (hEN := hE.1) (hPN := internal_pair_l O Z g)
      (hEM := Z.1) (hPM := KP.exists_pair (ZF.modelsKP Z)) ff⟩
  intro X hX
  have xp : E.mem X.val (e P) := hp ▸ hX
  obtain ⟨A,AP,ax⟩ := (ef P X.val).mp xp
  have sub := (power A).mp AP
  have old : F.mem X j ↔ M.mem A J := (show E.mem X.val j.val ↔ M.mem A J by rw [← ax,hj]; exact em)
  rw [old]
  constructor
  · intro AJ st
    obtain ⟨_,D,d,dis⟩ := (ns A).mp AJ
    have dH := ZF.h_subsets_l I Z lim hH kH D d.1.1
    let C : F.Domain := ⟨e D,ground D dH⟩
    have cC := (club C).mp (oc_image_club_l e ei ef d)
    obtain ⟨x,xX,xC⟩ := st.2 C cC
    obtain ⟨α,αA,eq⟩ := (ef A x.val).mp (ax.symm ▸ xX)
    exact dis α αA (em.mp (eq.symm ▸ xC))
  · intro no
    apply Classical.byContradiction
    intro AJ
    have st := stationary A ((ns_pos_iff_stationary_l ns A).mp ⟨sub,AJ⟩)
    apply no
    refine ⟨fun x hx => (show E.mem x.val a.val from ha.symm ▸ st.1 x.val (ax.symm ▸ hx)),fun C hc => ?_⟩
    obtain ⟨x,hx,hc⟩ := st.2 C.val ((club C).mpr hc)
    have xX : E.mem x X.val := ax ▸ hx
    exact ⟨⟨x,trY X.val X.property x xX⟩,xX,hc⟩

end YesMetaZFC.SetTheory.Pmax
