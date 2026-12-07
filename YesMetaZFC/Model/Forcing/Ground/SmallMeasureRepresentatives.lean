import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRows

/-! # 小强迫中测度商的地面函数代表 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {B R z b κ U : M.Domain} {G : M.Domain → Prop}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R z G

private set_predicate Sm_value_d / sm_value_m (b t p a v) in M :=
  ⟪∃ s, kpair0_sat_l(s,a,v) ∧ Sm_hit_d(b,t,p,s)⟫

private set_predicate Sm_defined_d / sm_defined_m (b t Q p a) in M :=
  ⟪∃ v ∈ Q, Sm_value_d(b,t,p,a,v)⟫

private set_predicate Sm_cover_row_d / sm_cover_row_m (b t Q U p A) in M :=
  ⟪(∃ C ∈ U, ∀ a ∈ C, Sm_defined_d(b,t,Q,p,a)) ∨
    ∀ a ∈ A, ¬ Sm_defined_d(b,t,Q,p,a)⟫

private set_predicate Sm_value_fill_d / sm_value_fill_m (b t Q p d a v) in M using Z.1 :=
  ⟪(v ∈ Q ∧ Sm_value_d(b,t,p,a,v)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(v,d) ∧ ¬ Sm_defined_d(b,t,Q,p,a))⟫

/-- 小强迫新增的旧载体到旧值域的函数，在一个原测度一集上由地面函数逐点给出。 -/
theorem sm_normalize_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D Q μ k : M.Domain} (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U)
    {f : (E).Domain} (ff : (E).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) f (e D) (e Q)) :
    ∃ g A, M.IsSetFunctionFromTo I g D Q ∧ M.mem A U ∧
      ∀ a v, M.mem a A → Rd_entry_d a v g → Rd_entry_d (e a) (e v) f := by
  classical
  let kp := ZF.modelsKP Z
  have ZE := preserves_zf_l O Z gen
  obtain_dep ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I D Q
  have pE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef prod
  obtain ⟨t,trace⟩ := sm_trace_l O gen hb ei ec (D := S) (X := f) (by
    intro w hw
    obtain_dep ⟨a,v,av⟩ := ff.1.1 w hw
    have row : Rd_entry_d a v f := ⟨w,av,hw⟩
    exact (pE w).mpr ⟨a,ff.input_mem_of_pairMember row,v,ff.output_mem_of_pairMember row,av⟩)
  have hit p (hp : G p) a v (r : Sm_value_d b t p a v) : Rd_entry_d (e a) (e v) f := by
    obtain_dep ⟨s,pair,h⟩ := r
    exact ⟨e s,image_kpair_l e ef pair,(trace s).mpr ⟨p,hp,h⟩⟩
  have accept a v (av : Rd_entry_d (e a) (e v) f) :
      ∃ p, G p ∧ Sm_value_d b t p a v := by
    obtain_dep ⟨s,pair⟩ := (I).total a v
    obtain_dep ⟨w,pr,wf⟩ := av
    have e₀ := kpair_unique_l E ZE.1 pr (image_kpair_l e ef pair)
    obtain_dep ⟨p,hp,h⟩ := (trace s).mp (e₀ ▸ wf)
    exact ⟨p,hp,s,pair,h⟩
  have large : ∃ p, G p ∧ ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Sm_defined_d b t Q p a := by
    apply Classical.byContradiction
    intro none
    let ρ : Env M 4 := ⟨fun i => [U,Q,t,b].get i,fun _ => b⟩
    let φ : BinarySchema 4 := {code := closedₛ (sm_cover_row_m (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)}
    have spec p A : φ.denote ρ p A ↔ Sm_cover_row_d b t Q U p A := readₛ sm_cover_row_sat_l Z.1 ..
    obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z D
    obtain_dep ⟨F,hF,law⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := B) (Y := U) (fun p _ => by
      let ξ : Env M 4 := ⟨fun i => [p,Q,t,b].get i,fun _ => b⟩
      let ψ : UnarySchema 4 := {code := closedₛ (sm_defined_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
      obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z ψ ξ D
      have val a : M.mem a A ↔ M.mem a D ∧ Sm_defined_d b t Q p a :=
        (sep a).trans (and_congr_right fun _ => readₛ sm_defined_sat_l Z.1 (ξ.push a) ..)
      obtain_dep ⟨C,comp⟩ := KP.difference_exists_d kp A D
      rcases FilterZF.maximal_decides_d kp power ultra (fun a ha => ((val a).mp ha).1) comp with aU | cU
      · exact ⟨D,ultra.1.2.1,(spec p D).mpr (.inl ⟨A,aU,fun a ha => ((val a).mp ha).2⟩)⟩
      · exact ⟨C,cU,(spec p C).mpr (.inr (fun a ha h => ((comp a).mp ha).2
          ((val a).mpr ⟨((comp a).mp ha).1,h⟩)))⟩)
    obtain_dep ⟨C,cU,inter⟩ := sm_inter_l Z ultra.1.2.1 complete hμ size hF
    obtain_dep ⟨a,ac⟩ := ultra.2.1 C cU
    obtain_dep ⟨v,vq,av⟩ := ff.2.2 (e a) ((image_member_l e ei ef).mpr (ultra.1.1 C cU a ac))
    obtain ⟨v₀,vQ,rfl⟩ := (ef Q v).mp vq
    obtain_dep ⟨p,hp,row⟩ := accept a v₀ av
    have pb := (gen.proper p hp).1
    obtain_dep ⟨A,_,pA⟩ := hF.2.2 p pb
    exact ((spec p A).mp (law p A pA)).elim (fun h => none ⟨p,hp,h⟩)
      (fun avoid => avoid a (inter p pb A pA a ac) ⟨v₀,vQ,row⟩)
  obtain_dep ⟨p,hp,A,aU,all⟩ := large
  obtain_dep ⟨a,aa⟩ := ultra.2.1 A aU
  obtain_dep ⟨d,dQ,_⟩ := all a aa
  let ρ : Env M 5 := ⟨fun i => [d,p,Q,t,b].get i,fun _ => b⟩
  let φ : BinarySchema 5 := {code := closedₛ (sm_value_fill_m (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat a v : φ.denote ρ a v ↔ Sm_value_fill_d b t Q p d a v := readₛ sm_value_fill_sat_l CM ..
  obtain_dep ⟨g,fg,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := Q)
    (fun a _ => by
      by_cases h : Sm_defined_d b t Q p a
      · obtain_dep ⟨v,vQ,av⟩ := h
        exact ⟨v,(sat a v).mpr (.inl ⟨vQ,av⟩)⟩
      · exact ⟨d,(sat a d).mpr (.inr ⟨rfl,h⟩)⟩)
    (fun a _ v v' hv hv' => by
      rcases (sat a v).mp hv with ⟨vQ,av⟩ | ⟨rfl,no⟩ <;>
        rcases (sat a v').mp hv' with ⟨vQ',av'⟩ | ⟨rfl,no'⟩
      · exact ei (ff.1.2 (e a) (e v) (e v') (hit p hp a v av) (hit p hp a v' av'))
      · exact (no' ⟨v,vQ,av⟩).elim
      · exact (no ⟨v',vQ',av'⟩).elim
      · rfl)
    (fun a v _ hv => ((sat a v).mp hv).elim And.left (fun h => h.1.symm ▸ dQ))
  exact ⟨g,A,fg,aU,fun a v aa av => ((sat a v).mp ((law a v).mp av).2).elim
    (fun h => hit p hp a v h.2) (fun h => (h.2 (all a aa)).elim)⟩

end YesMetaZFC.Model.Forcing.Internal
