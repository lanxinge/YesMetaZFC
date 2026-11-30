import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRepresentatives

/-! # 小强迫保持规范序数商的序型和旧代表标签 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {B R b κ U : M.Domain} {G : M.Domain → Prop}
variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "E" => extension_l M Z B R B G

private set_predicate Rq_lifted_quotient_row_d / rq_lifted_quotient_row_m (θ V A q f a) in M :=
  ⟪∃ g ∈ A, rd_entry0_sat_l(g,a,q) ∧ Rp_eq_d(θ,V,f,g)⟫

/-- 在实际小扩张中，全部新增代表仍可使用原序型的序数标签。
    旧代表的标签逐点等于规范名称的像。 -/
theorem rq_forcing_quotient_l (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    {D θ A δ q μ k : M.Domain} (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U)
    (h : Rq_ordinal_quotient_d Z D θ U A δ q) :
    let ZE := preserves_zf_l O Z gen
    ∃ V A' q', FilterZF.Maximal_d (ℳ := E) (e D) V ∧ Ed_complete_d (e κ) (e D) V ∧
      (∀ X, (E).mem X V ↔ (E).MemberSubset X (e D) ∧ ∃ C, M.mem C U ∧ (E).MemberSubset (e C) X) ∧
      Rq_ordinal_quotient_d ZE (e D) (e θ) V A' (e δ) q' ∧
      (∀ g a, Rd_entry_d g a q ↔ Rd_entry_d (e g) (e a) q') := by
  let XE := E
  let ZE := preserves_zf_l O Z gen
  let kp := ZF.modelsKP Z
  let ke := ZF.modelsKP ZE
  let J := kp_pair_l ke
  have mem {a c} := image_member_l e ei ef (a := a) (b := c)
  have entry a v f := image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 a v f
  have moved {a X Y} (fn : M.IsSetFunctionFromTo I a X Y) :=
    image_function_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef fn
  obtain ⟨V,v,comp,basis,trace⟩ := sm_complete_l CM O gen hb ei ef ec hμ size ultra complete
  have base := v.1.base_l
  have oq := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z gen) h.ordinal
  obtain ⟨A',space⟩ := ZF.exists_functionSpace ZE J (e D) (e θ)
  have large {P : M.Domain → Prop} {P' : XE.Domain → Prop} (p : ∀ i, P i ↔ P' (e i)) :
      (∃ C, M.mem C U ∧ ∀ i, M.mem i C → P i) ↔ ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → P' i := by
    constructor
    · rintro ⟨C,cU,read⟩
      refine ⟨e C,(trace C).mpr cU,fun i ic => ?_⟩
      obtain ⟨a,ac,rfl⟩ := (ef C i).mp ic
      exact (p a).mp (read a ac)
    · rintro ⟨C,cV,read⟩
      obtain ⟨_,L,lU,lc⟩ := (basis C).mp cV
      exact ⟨L,lU,fun i il => (p i).mpr (read (e i) (lc (e i) (mem.mpr il)))⟩
  have eq_read g f : Rp_eq_d θ U g f ↔ Rp_eq_d (e θ) V (e g) (e f) := large (fun i => by
    constructor
    · rintro ⟨a,aθ,ig,if'⟩
      exact ⟨e a,mem.mpr aθ,(entry i a g).mp ig,(entry i a f).mp if'⟩
    · rintro ⟨a,aθ,ig,if'⟩
      obtain ⟨b,bθ,rfl⟩ := (ef θ a).mp aθ
      exact ⟨b,bθ,(entry i b g).mpr ig,(entry i b f).mpr if'⟩)
  have lt_read g f : (∃ C, M.mem C U ∧ ∀ i, M.mem i C → Rq_point_d θ g f i) ↔
      ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → Rq_point_d (e θ) (e g) (e f) i := large (fun i => by
    constructor
    · rintro ⟨a,aθ,b,bθ,ig,if',ab⟩
      exact ⟨e a,mem.mpr aθ,e b,mem.mpr bθ,(entry i a g).mp ig,(entry i b f).mp if',mem.mpr ab⟩
    · rintro ⟨a,aθ,b,bθ,ig,if',ab⟩
      obtain ⟨a₀,aθ₀,rfl⟩ := (ef θ a).mp aθ
      obtain ⟨b₀,bθ₀,rfl⟩ := (ef θ b).mp bθ
      exact ⟨a₀,aθ₀,b₀,bθ₀,(entry i a₀ g).mpr ig,(entry i b₀ f).mpr if',mem.mp ab⟩)
  have normal {f} (ff : XE.IsSetFunctionFromTo J f (e D) (e θ)) :
      ∃ g, M.mem g A ∧ Rp_eq_d (e θ) V f (e g) := by
    obtain ⟨g,C,gg,cU,read⟩ := sm_normalize_l CM O gen hb ei ef ec hμ size ultra complete ff
    refine ⟨g,(h.space g).mpr gg,e C,(trace C).mpr cU,fun i ic => ?_⟩
    obtain ⟨a,ac,rfl⟩ := (ef C i).mp ic
    obtain ⟨b,bθ,ab⟩ := gg.2.2 a (ultra.1.1 C cU a ac)
    exact ⟨e b,mem.mpr bθ,read a b ac ab,(entry a b g).mp ab⟩
  let ρ : Env XE 4 := ⟨fun i => [e q,e A,V,e θ].get i,fun _ => e θ⟩
  let φ : BinarySchema 4 := {code := closedₛ (rq_lifted_quotient_row_m (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have sat f a : φ.denote ρ f a ↔ Rq_lifted_quotient_row_d (e θ) V (e A) (e q) f a :=
    readₛ rq_lifted_quotient_row_sat_l ZE.1 ..
  obtain ⟨q',qf,law⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J φ ρ (source := A') (target := e δ)
    (fun f fA => by
      obtain ⟨g,gA,eq⟩ := normal ((space f).mp fA)
      obtain ⟨a,_,ga⟩ := h.function.2.2 g gA
      exact ⟨e a,(sat f (e a)).mpr ⟨e g,mem.mpr gA,(entry g a q).mp ga,eq⟩⟩)
    (fun f fA a b fa fb => by
      obtain ⟨g,gA,ga,fg⟩ := (sat f a).mp fa
      obtain ⟨j,jA,jb,fj⟩ := (sat f b).mp fb
      obtain ⟨g,gA,rfl⟩ := (ef A g).mp gA
      obtain ⟨j,jA,rfl⟩ := (ef A j).mp jA
      obtain ⟨a,aδ,rfl⟩ := (ef δ a).mp ((moved h.function).output_mem_of_pairMember ga)
      obtain ⟨b,bδ,rfl⟩ := (ef δ b).mp ((moved h.function).output_mem_of_pairMember jb)
      have eq := fg.symm_l.trans_l base (fn0_of_function_l ke ((space f).mp fA)) fj
      exact congrArg e (((h.read g j a b ((entry g a q).mpr ga) ((entry j b q).mpr jb)).1).mpr
        ((eq_read g j).mpr eq)))
    (fun f a _ fa => (fa |> (sat f a).mp).elim fun _ row => (moved h.function).output_mem_of_pairMember row.2.1)
  have old {g a} (ga : Rd_entry_d g a q) : Rd_entry_d (e g) (e a) q' := by
    have gA := h.function.input_mem_of_pairMember ga
    have fn := moved ((h.space g).mp gA)
    exact (law (e g) (e a)).mpr ⟨(space (e g)).mpr fn,(sat (e g) (e a)).mpr
      ⟨e g,mem.mpr gA,(entry g a q).mp ga,rp_eq_refl_l base (fn0_of_function_l ke fn)⟩⟩
  have from_row {f a} (fa : Rd_entry_d f a q') :
      ∃ g b, Rd_entry_d g b q ∧ e b = a ∧ Rp_eq_d (e θ) V f (e g) := by
    obtain ⟨g,gA,ga,eq⟩ := (sat f a).mp ((law f a).mp fa).2
    obtain ⟨g,gA,rfl⟩ := (ef A g).mp gA
    obtain ⟨b,bδ,rfl⟩ := (ef δ a).mp ((moved h.function).output_mem_of_pairMember ga)
    exact ⟨g,b,(entry g b q).mpr ga,rfl,eq⟩
  obtain ⟨S,_,rel⟩ := wf_membership_l ZE (e θ)
  have point g f : Rp_rel_d J (e θ) V S g f ↔
      ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → Rq_point_d (e θ) g f i := by
    refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    refine exists_congr fun a => and_congr_right fun aθ => exists_congr fun b => and_congr_right fun bθ => ?_
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => ((rel a b).mp h).2.2,fun h => (rel a b).mpr ⟨aθ,bθ,h⟩⟩
  refine ⟨V,A',q',v,comp,basis,⟨space,oq,qf,?_,?_⟩,fun g a => ⟨old,?_⟩⟩
  · intro a aδ
    obtain ⟨a,aδ₀,rfl⟩ := (ef δ a).mp aδ
    obtain ⟨g,gA,ga⟩ := h.onto a aδ₀
    exact ⟨e g,(space (e g)).mpr (moved ((h.space g).mp gA)),old ga⟩
  · intro f g a b fa gb
    obtain ⟨f₀,a₀,fa₀,rfl,ef₀⟩ := from_row fa
    obtain ⟨g₀,b₀,gb₀,rfl,eg₀⟩ := from_row gb
    have ff := fn0_of_function_l ke ((space f).mp (qf.input_mem_of_pairMember fa))
    have gg := fn0_of_function_l ke ((space g).mp (qf.input_mem_of_pairMember gb))
    have ff₀ := fn0_of_function_l ke (moved ((h.space f₀).mp (h.function.input_mem_of_pairMember fa₀)))
    have gg₀ := fn0_of_function_l ke (moved ((h.space g₀).mp (h.function.input_mem_of_pairMember gb₀)))
    have eq : Rp_eq_d (e θ) V (e f₀) (e g₀) ↔ Rp_eq_d (e θ) V f g :=
      ⟨fun p => (ef₀.trans_l base ff₀ p).trans_l base gg₀ eg₀.symm_l,
        fun p => (ef₀.symm_l.trans_l base ff p).trans_l base gg eg₀⟩
    have order := rp_rel_congr_l J (R := S) base ff gg ff₀ gg₀ ef₀ eg₀
    have prev := h.read f₀ g₀ a₀ b₀ fa₀ gb₀
    exact ⟨(show e a₀ = e b₀ ↔ a₀ = b₀ from ⟨fun h => ei h,congrArg e⟩).trans
        (prev.1.trans ((eq_read f₀ g₀).trans eq)),
      mem.trans (prev.2.trans ((lt_read f₀ g₀).trans
        ((point (e f₀) (e g₀)).symm.trans (order.symm.trans (point f g)))))⟩
  · intro ga
    have gf := (space (e g)).mp (qf.input_mem_of_pairMember ga)
    let ξ : Env M 3 := ⟨fun i => [D,θ,g].get i,fun _ => g⟩
    have tr := delta0_image_l e ei ef (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ξ
    have gf₀ : Fn0_d D θ g := (fn0_sat_l Z.1 ξ ..).mp
      (tr.mpr ((fn0_sat_l ZE.1 (image_env_l e ξ) ..).mpr (fn0_of_function_l ke gf)))
    obtain ⟨a₀,_,ga₀⟩ := h.function.2.2 g ((h.space g).mpr (fn0_function_l kp gf₀))
    exact ei (qf.1.2 (e g) (e a₀) (e a) (old ga₀) ga) ▸ ga₀

end YesMetaZFC.SetTheory.LargeCardinal
