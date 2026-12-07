import YesMetaZFC.SetTheory.Stationary.CountableRankHeight

/-! # 秩段外常值像在低塔坍塌中的实际迹 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 即使地面集合 B 本身达到 m，只要 B 的成员在 Vₘ，扩张即可分离 j∞(B) 的完整迹。 -/
theorem cr_rank_trace_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S C₀ S₀ j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    (lo : Wc_iso_d C₀ S₀ D F) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C)
    {b t : (N).Domain} {B : M.Domain}
    (rel : Cr_rank_iso_d hZFC h e q j F D b) (it : Cr_image_d hZFC h B t) (sub : M.MemberSubset B W) :
    ∃ T, E.MemberSubset T D ∧ ∀ x, E.mem x T ↔
      ∃ p, (N).mem p t ∧ Cr_rank_copy_d hZFC h e q j F p x := by
  let σ : Env E 6 := ⟨fun i => [e B,e W,A,q,j,F].get i,fun _ => A⟩
  let φ : UnarySchema 6 := { code := closedₛ set[7] ⟪∃ f a c y,
    f ∈ ⌜(Term.bound 3)⌝ₛ ∧ a ∈ ⌜(Term.bound 2)⌝ₛ ∧ ⌜fn0_m⌝ₚ(a,⌜(Term.bound 1)⌝ₛ,f) ∧
    ⌜rd_entry0_m⌝ₚ(f,c,⌜(Term.bound 4)⌝ₛ) ∧ ⌜rd_entry0_m⌝ₚ(y,c,⌜(Term.bound 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(y,⌜(Term.bound 0)⌝ₛ,⌜(Term.bound 6)⌝ₛ)⟫ }
  have read x : φ.denote σ x ↔ ∃ f a c y, E.mem f A ∧ E.mem a (e W) ∧ Fn0_d a (e B) f ∧
      Rd_entry_d f c q ∧ Rd_entry_d y c j ∧ Rd_entry_d y x F := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,fn0_sat_l hE.1,rd_entry0_sat_l hE.1]
    rfl
  obtain_dep ⟨T,hT⟩ := ZF.separation_exists_d hE φ σ D
  refine ⟨T,fun x hx => ((hT x).mp hx).1,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨f,a,c,y,hf,ha,fn,fc,yc,yx⟩ := (read x).mp ((hT x).mp hx).2
    obtain ⟨r,hr,rfl⟩ := (quot.representatives f).mp hf
    obtain ⟨d,_,rfl⟩ := (full W a).mp ha
    have fn' := (fe_fn_image_l Z.1 hE.1 e inj full d B r.graph).mpr fn
    have eq := fn'.domain_eq_l Z.1 hr.2
    have fnB := fn0_function_l (ZF.modelsKP Z) (eq ▸ fn' : Fn0_d r.condition B r.graph)
    obtain_dep ⟨v,iv,hv⟩ := ft_representative_member_l Z h.order h.generic r fnB
    obtain_dep ⟨p,px⟩ := (rel.right x).mp (lo.function.bound_l yx).2
    obtain_dep ⟨y',⟨c',yc',pc'⟩,y'x⟩ := px
    have ey := lo.injective y (lo.function.bound_l yx).1 y' (lo.function.bound_l y'x).1 x
      (lo.function.bound_l yx).2 yx y'x
    have relr : Fe_corresponds_d Z h.order h.generic e W q (ft_class_l Z h.order h.generic r) c :=
      ⟨r,hr,rfl,fc⟩
    have eq' : c = c' := map.1.1.2 y c c' yc (ey.symm ▸ yc')
    have ev := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) iv it).mpr rfl
    have ep := (relr.equality_l Z h.order h.generic quot pc').mpr eq'
    exact ⟨p,(cr_to_high_member_l Z h.order h.generic ω η p t).mp (ep ▸ ev ▸ hv),
      y',⟨c',yc',pc'⟩,y'x⟩
  · rintro ⟨p,pt,px⟩
    obtain_dep ⟨r,er,fn⟩ := ft_image_representative_l Z h.order h.generic it
      ((cr_to_high_member_l Z h.order h.generic ω η p t).mpr pt)
    have hr : M.mem r.condition W := ((h.carrier r.condition).mp (h.generic.proper _ r.generic).1).1
    have fnW := Structure.IsSetFunctionFromTo.mono_target_l I fn sub
    obtain_dep ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l hZFC h.omega above regular strong h.rank hr
    obtain_dep ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z regular hμ small hr h.rank fnW
    have hr' : Fe_bounded_d Z W r := ⟨graph,fn0_of_function_l (ZF.modelsKP Z) fnW⟩
    have allowed := (quot.representatives _).mpr ⟨r,hr',rfl⟩
    obtain_dep ⟨c,_,fc⟩ := quot.function.2.1 (e r.graph) allowed
    obtain_dep ⟨y,⟨c',yc',pc'⟩,yx⟩ := px
    have relr : Fe_corresponds_d Z h.order h.generic e W q ((k) p) c := ⟨r,hr',er,fc⟩
    have eq := (relr.equality_l Z h.order h.generic quot pc').mp rfl
    exact (hT x).mpr ⟨(lo.function.bound_l yx).2,(read x).mpr ⟨e r.graph,e r.condition,c,y,allowed,
      (image_member_l e inj full).mpr hr,(fe_fn_image_l Z.1 hE.1 e inj full ..).mp
        (fn0_of_function_l (ZF.modelsKP Z) fn),fc,eq.symm ▸ yc',yx⟩⟩

end YesMetaZFC.SetTheory.Stationary
