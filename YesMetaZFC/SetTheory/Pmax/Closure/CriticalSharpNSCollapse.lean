import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSSeed
import YesMetaZFC.SetTheory.Pmax.Closure.FiniteDecode

/-! # 原 NS 泛型超幂回收地面的 Ω 可编号传递集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 在原始超幂中沿实际编号的像拉回旧值域，恰好分离出整个地面载体的常值像。 -/
private theorem cl_ns_constant_slice_l {Ω X e : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (en : M.IsSetInjectionFromTo I e X Ω)
    (subsets : let N := nu_pred_structure_l I hU Z
      ∀ A, M.MemberSubset A Ω → ∃ t : N.Domain,
        ∀ q, N.mem q t ↔ ∃ a, M.mem a A ∧ Nu_pred_image_d I hU a q) :
    let N := nu_pred_structure_l I hU Z
    ∃ D : N.Domain, ∀ q, N.mem q D ↔ ∃ x, M.mem x X ∧ Nu_pred_image_d I hU x q := by
  let N := nu_pred_structure_l I hU Z
  let nZ := ZFC.models_zf_l (nu_pred_models_zfc_l hU CM)
  let J := kp_pair_l (ZF.modelsKP nZ)
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I en.1.1 en.1.2.1
  obtain_dep ⟨Y,hY⟩ := subsets A (fun a ha => ((ran a).mp ha).elim fun _ h => en.1.output_mem_of_pairMember h)
  obtain_dep ⟨P,hP⟩ := nu_pred_image_total_l I hU Z X
  obtain_dep ⟨g,hg⟩ := nu_pred_image_total_l I hU Z e
  obtain_dep ⟨o,ho⟩ := nu_pred_image_total_l I hU Z Ω
  have fn := nu_pred_injection_l hU CM hP ho hg en
  have entry {x a : M.Domain} {p q : N.Domain} (hx : Nu_pred_image_d I hU x p) (ha : Nu_pred_image_d I hU a q) :=
    nu_pred_entry_l hU CM hx ha hg
  let ψ : UnarySchema 2 := {
    code := closedₛ[⟨⟨rfl,rfl⟩,Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl⟩] Formula.existsMem (.bound 1) (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 3)) }
  let σ : Env N 2 := ⟨Fin.cases Y (fun _ => g),fun _ => g⟩
  have sat q : ψ.denote σ q ↔ ∃ a, N.mem a Y ∧ Rd_entry_d q a g := by
    apply (UnarySchema.read_open _ _ σ q).trans
    refine (Formula.satisfies_existsMem_iff (σ.push q) (.bound 1) _).trans ?_
    exact exists_congr fun a => and_congr Iff.rfl
      (Formula.satisfies_orderedPairMem_iff J ((σ.push q).push a) (.bound 1) .newest (.bound 3))
  obtain_dep ⟨D,read⟩ := ZF.separation_exists_d nZ ψ σ P
  refine ⟨D,fun q => ((read q).trans (and_congr_right fun _ => sat q)).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,a,aY,qa⟩
    obtain_dep ⟨t,tA,ta⟩ := (hY a).mp aY
    obtain_dep ⟨x,xt⟩ := (ran t).mp tA
    obtain_dep ⟨p,xp⟩ := nu_pred_image_total_l I hU Z x
    have eq := fn.2 q p a qa ((entry xp ta).mpr xt)
    exact ⟨x,en.1.input_mem_of_pairMember xt,eq.symm ▸ xp⟩
  · rintro ⟨x,xX,xq⟩
    obtain_dep ⟨a,_,xa⟩ := en.1.2.2 x xX
    obtain_dep ⟨b,ab⟩ := nu_pred_image_total_l I hU Z a
    exact ⟨(nu_pred_image_member_l I hU xq hP).mpr xX,b,(hY b).mpr ⟨a,(ran a).mpr ⟨x,xa⟩,ab⟩,
      (entry xq ab).mpr xa⟩

/-- NS 原始商内部的 Mostowski 坍塌回收每个实际 Ω 可编号传递集。
    良基性沿常值成员对应从地面传入，因而只要求原截面的外部良基性。 -/
theorem cl_ns_transitive_cover_l {Ω X : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d Ω U)
    (subsets : let N := nu_pred_structure_l I hU Z
      ∀ A, M.MemberSubset A Ω → ∃ t : N.Domain,
        ∀ q, N.mem q t ↔ ∃ a, M.mem a A ∧ Nu_pred_image_d I hU a q)
    (tr : M.TransitiveSet X) (size : M.CardinalLessOrEqual I X Ω)
    (wf : WellFounded (fun x y : {a // M.mem a X} => M.mem x.val y.val)) :
    let N := nu_pred_structure_l I hU Z
    ∃ T : N.Domain, N.TransitiveSet T ∧
      ∃ f : {a // M.mem a X} → {p // N.mem p T}, Function.Injective f ∧ Function.Surjective f ∧
        (∀ x y, N.mem (f x).val (f y).val ↔ M.mem x.val y.val) ∧
        ∀ A : M.Domain, ∃ B : N.Domain, ∀ q, N.mem q B ↔
          ∃ x : {a // M.mem a X}, M.mem x.val A ∧ q = (f x).val := by
  let N := nu_pred_structure_l I hU Z
  have model := nu_pred_models_zfc_l hU CM
  let nZ := ZFC.models_zf_l model
  let nk := ZF.modelsKP nZ
  obtain_dep ⟨e,en⟩ := size
  obtain_dep ⟨D,hD⟩ := cl_ns_constant_slice_l CM hU en subsets
  obtain_dep ⟨E,edge⟩ := rd_fun_exists_l nk .mem D D D
  have read {a b : N.Domain} := cl_mem_graph_l (x := a) (y := b) nk edge
  let P := {x : M.Domain // M.mem x X}
  let D₀ := {q : N.Domain // N.mem q D}
  have each (q : D₀) : ∃ x : P, Nu_pred_image_d I hU x.val q.val := by
    obtain_dep ⟨x,hx,im⟩ := (hD q.val).mp q.property
    exact ⟨⟨x,hx⟩,im⟩
  obtain_dep ⟨b,hb⟩ := Classical.axiomOfChoice each
  have onto : Function.Surjective b := by
    intro x
    obtain_dep ⟨q,hq⟩ := nu_pred_image_total_l I hU Z x.val
    let y : D₀ := ⟨q,(hD q).mpr ⟨x.val,x.property,hq⟩⟩
    exact ⟨y,Subtype.ext ((nu_pred_image_eq_l I hU (hb y) hq).mp rfl)⟩
  have inj : Function.Injective b := fun x y h => Subtype.ext
    ((nu_pred_image_eq_l I hU (hb x) (hb y)).mpr (congrArg Subtype.val h))
  have mem (x y : D₀) : N.mem x.val y.val ↔ M.mem (b x).val (b y).val :=
    nu_pred_image_member_l I hU (hb x) (hb y)
  have well : WellFounded (fun x y : D₀ => Rd_entry_d x.val y.val E) :=
    Subrelation.wf (fun {x y} h => (mem x y).mp (read.mp h).2.2) (InvImage.wf b wf)
  have ext : Wc_ext_d D E := by
    intro p hp q hq same
    let x : D₀ := ⟨p,hp⟩
    let y : D₀ := ⟨q,hq⟩
    apply congrArg Subtype.val (inj (a₁ := x) (a₂ := y) ?_)
    apply Subtype.ext
    refine Z.1.eq_of_same_members (b x).val (b y).val (fun a => ⟨?_,?_⟩)
    · intro ax
      obtain_dep ⟨r,hr⟩ := onto ⟨a,tr (b x).val (b x).property a ax⟩
      have am : M.mem (b r).val (b x).val := hr.symm ▸ ax
      have ry := (same r.val r.property).mp (read.mpr ⟨r.property,hp,(mem r x).mpr am⟩)
      have eq : (b r).val = a := congrArg Subtype.val hr
      exact eq ▸ (mem r y).mp (read.mp ry).2.2
    · intro ay
      obtain_dep ⟨r,hr⟩ := onto ⟨a,tr (b y).val (b y).property a ay⟩
      have am : M.mem (b r).val (b y).val := hr.symm ▸ ay
      have rx := (same r.val r.property).mpr (read.mpr ⟨r.property,hq,(mem r y).mpr am⟩)
      have eq : (b r).val = a := congrArg Subtype.val hr
      exact eq ▸ (mem r x).mp (read.mp rx).2.2
  obtain_dep ⟨T,F,collapse⟩ := wc_iso_exists_l nk (ZF.separates_l nZ) (cl_wf_rel_of_well_l well) ext
  let T₀ := {q : N.Domain // N.mem q T}
  have values (p : D₀) : ∃ q : T₀, Rd_entry_d p.val q.val F := by
    obtain_dep ⟨q,hq,pq⟩ := collapse.function.2.1 p.val p.property
    exact ⟨⟨q,hq⟩,pq⟩
  obtain_dep ⟨g,hg⟩ := Classical.axiomOfChoice values
  have go : Function.Surjective g := by
    intro q
    obtain_dep ⟨p,hp,pq⟩ := collapse.onto q.val q.property
    let a : D₀ := ⟨p,hp⟩
    exact ⟨a,Subtype.ext ((fn0_function_l nk collapse.function).1.2 p _ _ (hg a) pq)⟩
  have gi : Function.Injective g := fun x y h => Subtype.ext
    (collapse.injective x.val x.property y.val y.property (g x).val (g x).property
      (hg x) (congrArg Subtype.val h ▸ hg y))
  have compare (x y : D₀) : N.mem (g x).val (g y).val ↔ M.mem (b x).val (b y).val :=
    (collapse.member _ x.property _ y.property _ (g x).property _ (g y).property (hg x) (hg y)).symm.trans
      (read.trans ((and_iff_right x.property).trans ((and_iff_right y.property).trans (mem x y))))
  obtain_dep ⟨a,ha⟩ := Classical.axiomOfChoice onto
  have ao : Function.Surjective a := fun p => ⟨b p,inj (ha (b p))⟩
  have ai : Function.Injective a := fun x y h => (ha x).symm.trans ((congrArg b h).trans (ha y))
  refine_pack ⟨T,collapse.transitive,g ∘ a,gi.comp ai,go.comp ao,?_,?_⟩
  · intro x y
    exact (compare (a x) (a y)).trans (by rw [ha x,ha y])
  · intro A
    obtain_dep ⟨P,pA⟩ := nu_pred_image_total_l I hU Z A
    let φ : UnarySchema 3 := {code := closedₛ Formula.existsMem (.bound 1) (.conj (.mem .newest (.bound 3))
      (rd_entry0_m .newest (.bound 1) (.bound 4)))}
    let ρ : Env N 3 := ⟨Fin.cases D (Fin.cases P fun _ => F),fun _ => T⟩
    have sat q : φ.denote ρ q ↔ ∃ v, N.mem v D ∧ N.mem v P ∧ Rd_entry_d v q F := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff,rd_entry0_sat_l nk.1]
      rfl
    obtain_dep ⟨B,hB⟩ := ZF.separation_exists_d nZ φ ρ T
    refine ⟨B,fun q => (hB q).trans ((and_congr_right fun _ => sat q).trans ⟨?_,?_⟩)⟩
    · rintro ⟨_,v,hD,hP,vq⟩
      let p : D₀ := ⟨v,hD⟩
      have u : M.mem (b p).val A := (nu_pred_image_member_l I hU (hb p) pA).mp hP
      have ep : a (b p) = p := inj (ha (b p))
      exact ⟨b p,u,((fn0_function_l nk collapse.function).1.2 v _ q (hg p) vq).symm.trans
        (congrArg (fun x => (g x).val) ep.symm)⟩
    · rintro ⟨x,hx,rfl⟩
      let p := a x
      have u : M.mem (b p).val A := (ha x).symm ▸ hx
      exact ⟨(g p).property,p.val,p.property,(nu_pred_image_member_l I hU (hb p) pA).mpr u,hg p⟩

end YesMetaZFC.SetTheory.Pmax
