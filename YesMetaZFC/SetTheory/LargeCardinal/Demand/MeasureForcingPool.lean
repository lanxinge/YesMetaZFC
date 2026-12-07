import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePoolQuotients
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingProjection

/-! # 同一小扩张内的整池超滤与规范商 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Rq_forcing_chart_d / rq_forcing_chart_m (κ θ U J d) in M using Z, Z.1 :=
  ⟪∃ c X A δ q V A' r, rd_entry0_sat_l(U,c,J) ∧ Rd_quad_d(c,X,A,δ,q) ∧
    Rd_quad_d(d,V,A',δ,r) ∧ FilterZF.maximal_sat_d(X,V) ∧ Ed_complete_d(κ,X,V) ∧
    (∀ B, B ∈ V ↔ B ⊆ X ∧ ∃ C ∈ U, C ⊆ B) ∧ rq_ordinal_spec_sat_l(X,θ,V,A',δ,r) ∧
    ∀ f ∈ A, ∀ a ∈ δ, rd_entry0_sat_l(f,a,q) → rd_entry0_sat_l(f,a,r)⟫

private set_predicate Rq_lifted_measure_d / rq_lifted_measure_m (F U V) in M :=
  ⟪∃ c A δ q, rd_entry0_sat_l(U,c,F) ∧ Rd_quad_d(c,V,A,δ,q)⟫

/-- 规范提升共用一张表。旧测度名作索引，避免在扩张中重选序型或标签。 -/
structure Rq_lifted_pool_d (κ θ U_t J C F : M.Domain) : Prop where
  function : Fn0_d U_t C F
  row : ∀ U c, Rd_entry_d U c F →
    ∃ d X A δ q V A' r, Rd_entry_d U d J ∧ Rd_quad_d d X A δ q ∧ Rd_quad_d c V A' δ r ∧
      FilterZF.Maximal_d (ℳ := M) X V ∧ Ed_complete_d κ X V ∧
      (∀ B, M.mem B V ↔ M.MemberSubset B X ∧ ∃ C, M.mem C U ∧ M.MemberSubset C B) ∧
      Rq_ordinal_quotient_d Z X θ V A' δ r ∧
      ∀ f, M.mem f A → ∀ a, M.mem a δ → Rd_entry_d f a q → Rd_entry_d f a r

section
variable {B R b : M.Domain} {G : M.Domain → Prop} (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "E" => extension_l M Z₀ B R B G

/-- 一次收集原池全部实际提升，得到原名到新测度的实际双射和同索引的规范商表。 -/
theorem rq_force_pool_l (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    {ω P κ θ U_t C J μ k : M.Domain} (hw : M.IsOmega ω) (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z₀)) k B μ)
    (pool : Rq_complete_pool_d ω P κ U_t) (chart : Rq_pool_quotients_d Z₀ ω P θ U_t C J) :
    let ZE := preserves_zf_l O Z₀ gen
    let K := kp_pair_l (ZF.modelsKP ZE)
    ∃ C' F V_t π, Rq_lifted_pool_d ZE (e κ) (e θ) (e U_t) (e J) C' F ∧
      (E).IsSetBijectionFromTo K π (e U_t) V_t ∧
      (∀ U V, Rd_entry_d U V π ↔ ∃ c A δ q, Rd_entry_d U c F ∧ Rd_quad_d c V A δ q) ∧
      Rq_complete_pool_d (e ω) (e P) (e κ) V_t := by
  let kp := ZF.modelsKP Z₀
  let ZE := preserves_zf_l O Z₀ gen
  let ke := ZF.modelsKP ZE
  let K := kp_pair_l ke
  let E₀ := E
  let CE := preserves_zfc_l O CM gen
  have mem {a d} := image_member_l e ei ef (a := a) (b := d)
  have edge a d f := image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 a d f
  have quad {c X A δ q} (code : Rd_quad_d c X A δ q) : Rd_quad_d (e c) (e X) (e A) (e δ) (e q) := by
    obtain_dep ⟨p,hp,s,hs,hc⟩ := code
    exact ⟨e p,image_kpair_l e ef hp,e s,image_kpair_l e ef hs,image_kpair_l e ef hc⟩
  have ew := image_omega_l (hEN := ZE.1) e ei ef Z₀ (internal_foundation_l O Z₀ gen) hw
    (fun T => KP.difference_exists_d ke T (e ω))
  let ρ : Env E₀ 3 := ⟨fun i => [e J,e θ,e κ].get i,fun _ => e J⟩
  let φ : BinarySchema 3 := {code := closedₛ (rq_forcing_chart_m (.bound 4) (.bound 3) (.bound 1) (.bound 2) .newest)}
  have sat U d : φ.denote ρ U d ↔ Rq_forcing_chart_d (e κ) (e θ) U (e J) d := readₛ rq_forcing_chart_sat_l ZE ..
  obtain_dep ⟨C',F,ff,law⟩ := ZFC.collect_choice_l K CE φ ρ (e U_t) (fun U hu => by
    obtain ⟨U,u_t,rfl⟩ := (ef U_t U).mp hu
    obtain_dep ⟨c,_,uc⟩ := chart.function.2.1 U u_t
    obtain_dep ⟨n,X,A,δ,q,nw,code,xx,u,h⟩ := chart.row U c uc
    obtain_dep ⟨m,Y,_,yy,u',comp⟩ := pool U u_t
    have eq := Z₀.1.eq_of_same_members Y X fun v => ⟨u.1.1 Y u'.1.2.1 v,u'.1.1 X u.1.2.1 v⟩
    subst Y
    obtain_dep ⟨V,A',r,v,cv,basis,h',read⟩ := rq_forcing_quotient_l CM O gen hb ei ef ec hμ size u comp h
    obtain_dep ⟨d,new⟩ := rd_quad_exists_l ke V A' (e δ) r
    refine ⟨d,(sat (e U) d).mpr ⟨e c,e X,e A,e δ,e q,V,A',r,(edge U c J).mp uc,
      quad code,new,v,cv,?_,(rq_ordinal_spec_l ZE).mpr h',?_⟩⟩
    · intro B
      exact (basis B).trans (and_congr_right fun _ =>
        ⟨fun ⟨A,aU,ab⟩ => ⟨e A,mem.mpr aU,ab⟩,fun ⟨a,au,ab⟩ => by
          obtain ⟨A,aU,rfl⟩ := (ef U a).mp au
          exact ⟨A,aU,ab⟩⟩)
    · intro f fa a ha fq
      obtain ⟨f₀,_,rfl⟩ := (ef A f).mp fa
      obtain ⟨a₀,_,rfl⟩ := (ef δ a).mp ha
      exact (read f₀ a₀).mp ((edge f₀ a₀ q).mpr fq))
  have row U c (uc : Rd_entry_d U c F) := (sat U c).mp (law U c uc)
  have table : Rq_lifted_pool_d ZE (e κ) (e θ) (e U_t) (e J) C' F := by
    refine ⟨fn0_of_function_l ke ff,fun U c uc => ?_⟩
    obtain_dep ⟨d,X,A,δ,q,V,A',r,ud,code,new,v,cv,basis,h',read⟩ := row U c uc
    exact_pack ⟨d,X,A,δ,q,V,A',r,ud,code,new,v,cv,basis,(rq_ordinal_spec_l ZE).mp h',read⟩
  let ξ : Env E₀ 1 := ⟨fun _ => F,fun _ => F⟩
  let ψ : BinarySchema 1 := {code := closedₛ rq_lifted_measure_m (.bound 2) (.bound 1) .newest}
  have val U V : ψ.denote ξ U V ↔ Rq_lifted_measure_d F U V := readₛ rq_lifted_measure_sat_l ZE.1 ..
  obtain_dep ⟨S,π,pf,line⟩ := ZFC.collect_choice_l K CE ψ ξ (e U_t) (fun U hu => by
    obtain_dep ⟨c,_,uc⟩ := ff.2.2 U hu
    obtain_dep ⟨_,_,_,δ,_,V,A',r,_,_,new,_,_,_,_,_⟩ := row U c uc
    exact ⟨V,(val U V).mpr ⟨c,A',δ,r,uc,new⟩⟩)
  obtain_dep ⟨V_t,ran⟩ := ZF.exists_range_of_setFunction ZE K pf.1 pf.2.1
  have graph U V : Rd_entry_d U V π ↔ Rq_lifted_measure_d F U V := by
    refine ⟨fun h => (val U V).mp (line U V h),?_⟩
    rintro ⟨c,A,δ,q,uc,new⟩
    obtain_dep ⟨V',_,uv⟩ := pf.2.2 U (ff.input_mem_of_pairMember uc)
    obtain_dep ⟨c',A',δ',q',uc',new'⟩ := (val U V').mp (line U V' uv)
    have eq := ff.1.2 U c' c uc' uc
    subst c'
    exact (new'.unique_l new).1 ▸ uv
  have trace {U V : M.Domain} {W : E₀.Domain} (uv : Rd_entry_d (e U) W π) (u_t : M.mem U U_t) :
      (E₀).mem (e V) W ↔ M.mem V U := by
    obtain_dep ⟨c,A',δ',r,uc,new⟩ := (graph (e U) W).mp uv
    obtain_dep ⟨d,X,A,δ,q,V',A'',r',ud,code,new',v,cv,basis,h',read⟩ := table.row (e U) c uc
    have eq := (new'.unique_l new).1
    subst V'
    obtain_dep ⟨d₀,_,ud₀⟩ := chart.function.2.1 U u_t
    obtain_dep ⟨n,X₀,A₀,δ₀,q₀,_,code₀,_,u,_⟩ := chart.row U d₀ ud₀
    have jf := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef
      (fn0_function_l kp chart.function)
    have eq := jf.1.2 (e U) d (e d₀) ud ((edge U d₀ J).mp ud₀)
    subst d
    have eq := (code.unique_l (quad code₀)).1
    subst X
    constructor
    · intro vw
      obtain_dep ⟨vx,A,aU,av⟩ := (basis (e V)).mp vw
      obtain ⟨A₀,aU₀,rfl⟩ := (ef U A).mp aU
      exact u.1.2.2.1 A₀ V aU₀ ((image_subset_iff_l e ei ef).mp av) ((image_subset_iff_l e ei ef).mp vx)
    · intro vU
      exact (basis (e V)).mpr ⟨(image_subset_iff_l e ei ef).mpr (u.1.1 V vU),e V,mem.mpr vU,fun _ h => h⟩
  have pfn : (E₀).IsSetFunctionFromTo K π (e U_t) V_t :=
    ⟨pf.1,pf.2.1,fun U hu => (pf.2.2 U hu).imp fun V h => ⟨(ran V).mpr ⟨U,h.2⟩,h.2⟩⟩
  have inj : (E₀).IsSetInjective K π := by
    intro a d V av dv
    obtain ⟨U,u_t,rfl⟩ := (ef U_t a).mp (pf.input_mem_of_pairMember av)
    obtain ⟨W,w_t,rfl⟩ := (ef U_t d).mp (pf.input_mem_of_pairMember dv)
    exact congrArg e (Z₀.1.eq_of_same_members U W fun A => (trace av u_t).symm.trans (trace dv w_t))
  refine_pack ⟨C',F,V_t,π,table,⟨⟨pfn,inj⟩,fun V v => ((ran V).mp v).imp fun U h =>
    ⟨pf.input_mem_of_pairMember h,h⟩⟩,graph,fun V v => ?_⟩
  obtain_dep ⟨U,uv⟩ := (ran V).mp v
  obtain ⟨U,u_t,rfl⟩ := (ef U_t U).mp (pf.input_mem_of_pairMember uv)
  obtain_dep ⟨c,A',δ',r,uc,new⟩ := (graph (e U) V).mp uv
  obtain_dep ⟨d,X,A,δ,q,V',A'',r',ud,code,new',v,cv,basis,h',read⟩ := table.row (e U) c uc
  have eq := (new'.unique_l new).1
  subst V'
  obtain_dep ⟨d₀,_,ud₀⟩ := chart.function.2.1 U u_t
  obtain_dep ⟨n,X₀,A₀,δ₀,q₀,nw,code₀,xx,u,h⟩ := chart.row U d₀ ud₀
  have jf := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef (fn0_function_l kp chart.function)
  have eq := jf.1.2 (e U) d (e d₀) ud ((edge U d₀ J).mp ud₀)
  subst d
  have eq := (code.unique_l (quad code₀)).1
  subst X
  have nn := (mem (a := n) (d := ω)).mpr nw
  refine_pack ⟨e n,e X₀,nn,fun s => ⟨?_,?_⟩,v,cv⟩
  · intro sx
    obtain ⟨t,tx,rfl⟩ := (ef X₀ s).mp sx
    exact fn0_of_function_l ke (image_function_l (hEN := ZE.1) (hPN := KP.exists_pair ke)
      e ei ef (fn0_function_l kp ((xx t).mp tx)))
  · intro fs
    obtain_dep ⟨l,t,lw,ft,ln,ts⟩ := image_finite_function_pull_l Z₀ ZE e ei ef hw ew nn (fn0_function_l ke fs)
    subst s
    have eq := ei ln
    subst l
    exact mem.mpr ((xx t).mpr (fn0_of_function_l kp ft))

end
end YesMetaZFC.SetTheory.LargeCardinal
