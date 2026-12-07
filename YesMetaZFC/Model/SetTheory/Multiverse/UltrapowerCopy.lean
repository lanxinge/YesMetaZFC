import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerCover

/-! # 观察者内的超幂呈现

先在传递副本中识别内部函数，再在观察者中对这个实际代表集合取商。
商读到的等号和隶属仍然以原滤子的成员为证据。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u

/-- 函数域给定时，原模型中的函数图都有原模型中的值域界。 -/
theorem gh_rep_bound_l {M : Structure.{u}} (Z : M.Models ZF) (D F : M.Domain) :
    let I := kp_pair_l (ZF.modelsKP Z)
    (∃ C, Fn0_d D C F) ↔ M.IsSetFunction I F ∧ M.IsDomainOf I D F := by
  let I := kp_pair_l (ZF.modelsKP Z)
  refine ⟨fun ⟨_,g⟩ => ⟨(fn0_function_l (ZF.modelsKP Z) g).1,(fn0_function_l (ZF.modelsKP Z) g).2.1⟩,?_⟩
  rintro ⟨f,df⟩
  obtain_dep ⟨C,hC⟩ := ZF.exists_range_of_setFunction Z I f df
  have fC : M.IsSetFunctionFromTo I F D C := ⟨f,df,fun x hx => by
    obtain_dep ⟨y,xy⟩ := (df x).mp hx
    exact ⟨y,(hC y).mpr ⟨x,xy⟩,xy⟩⟩
  exact ⟨C,fn0_of_function_l (ZF.modelsKP Z) fC⟩

theorem gh_nu_copy_l (V : Mv_bg_m.{u}) (K : V.world_m) (Z : K.native_l.Models ZF)
    (tr : V.model.TransitiveSet K.carrier) (sm : Smem_d V.pair_l K.code K.carrier K.rel)
    (D U : K.native_l.Domain) (hU : FilterZF.IsFilter_d (ℳ := K.native_l) D U) :
    ∃ (Q : V.world_m) (q : V.model.Domain),
      let I := kp_pair_l (ZF.modelsKP Z)
      Mv_quotient_d Q q (fun f : Nu_rep_m I D => f.graph.val) (Nu_eq_d I U) (Nu_mem_d I U) ∧
        ∀ t x, V.model.PairMember V.pair_l t x q → ∃ f : Nu_rep_m I D, f.graph.val = t := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := V.pair_l
  let e : K.native_l.Domain → V.model.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l J sm tr
  have mem {x y : K.native_l.Domain} : V.model.mem x.val y.val ↔ K.native_l.mem x y :=
    image_member_l e ei full
  have pair (x y g : K.native_l.Domain) :
      K.native_l.PairMember I x y g ↔ V.model.PairMember J x.val y.val g.val :=
    image_entry_iff_l e ei full (KP.exists_pair (ZF.modelsKP Z)) V.zf.1 x y g
  have base : FilterZF.Base_d (ℳ := V.model) D.val U.val := by
    refine ⟨?_,mem.mpr hU.2.1,?_⟩
    · intro a ha x hx
      obtain ⟨A,hA,rfl⟩ := (full U a).mp ha
      obtain ⟨y,hy,rfl⟩ := (full A x).mp hx
      exact mem.mpr (hU.1 A hA y hy)
    · intro a b ha hb
      obtain ⟨A,hA,rfl⟩ := (full U a).mp ha
      obtain ⟨B,hB,rfl⟩ := (full U b).mp hb
      obtain_dep ⟨c,hc,hca,hcb⟩ := hU.2.2.2 A B hA hB
      exact ⟨c.val,mem.mpr hc,fun x hx => (full c x).mp hx |>.elim fun y ⟨hy,eq⟩ =>
        eq ▸ mem.mpr (hca y hy),fun x hx => (full c x).mp hx |>.elim fun y ⟨hy,eq⟩ =>
          eq ▸ mem.mpr (hcb y hy)⟩
  have fn (C F : K.native_l.Domain) : Fn0_d D C F ↔ Fn0_d D.val C.val F.val := by
    let ρ : Env K.native_l 3 := ⟨fun i => [D,C,F].get i,fun _ => F⟩
    let ψ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
    exact (fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (show ψ.IsDelta0 from fn0_delta_l ..) ρ).trans
        (fn0_sat_l V.zf.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  let ρ : Env V.model 2 := ⟨fun i => [K.carrier,D.val].get i,fun _ => D.val⟩
  let ψ : UnarySchema 2 := {code := closedₛ sfun_m (.bound 1) (.bound 2) .newest}
  obtain_dep ⟨G,hG⟩ := ZF.separation_exists_d V.zf ψ ρ K.carrier
  have rows t : V.model.mem t G ↔ Sfun_d K.carrier D.val t := by
    have read : ψ.denote ρ t ↔ Sfun_d K.carrier D.val t := readₛ sfun_sat_l V.zf.1 ..
    exact (hG t).trans ⟨fun h => read.mp h.2,fun h => ⟨h.1,read.mpr h⟩⟩
  have reps t : V.model.mem t G ↔ ∃ f : Nu_rep_m I D, f.graph.val = t := by
    rw [rows]
    constructor
    · rintro ⟨ht,C,hC,hf⟩
      let g : K.native_l.Domain := ⟨t,ht⟩
      obtain_dep ⟨f,dom⟩ := (gh_rep_bound_l Z D g).mp ⟨⟨C,hC⟩,(fn ⟨C,hC⟩ g).mpr hf⟩
      exact ⟨⟨g,f,dom⟩,rfl⟩
    · rintro ⟨f,rfl⟩
      obtain_dep ⟨C,hC⟩ := (gh_rep_bound_l Z D f.graph).mpr ⟨f.function,f.domain⟩
      exact ⟨f.graph.property,C.val,C.property,(fn C f.graph).mp hC⟩
  obtain_dep ⟨f,_⟩ := nu_const_exists_l I Z (κ := D) D
  obtain_dep ⟨c,p,X,R,h⟩ := rp_model_exists_l J V.zf base
    (fun t ht => ((rows t).mp ht).function_l tr) ⟨f.graph.val,(reps _).mpr ⟨f,rfl⟩⟩ K.rel
  let Q : V.world_m := ⟨c,X,R,h.code⟩
  have keys t x (hx : V.model.PairMember V.pair_l t x p) : ∃ f : Nu_rep_m I D, f.graph.val = t :=
    (reps t).mp (h.map.projection.input_mem_of_pairMember hx)
  have total (f : Nu_rep_m I D) : ∃ a : Q.native_l.Domain, V.model.PairMember V.pair_l f.graph.val a.val p := by
    obtain_dep ⟨a,ha,fa⟩ := h.map.projection.2.2 f.graph.val ((reps _).mpr ⟨f,rfl⟩)
    exact ⟨⟨a,ha⟩,fa⟩
  have onto (a : Q.native_l.Domain) : ∃ f : Nu_rep_m I D, V.model.PairMember V.pair_l f.graph.val a.val p := by
    obtain_dep ⟨t,ht⟩ := (h.map.range a.val).mp a.property
    obtain ⟨f,rfl⟩ := keys t a.val ht
    exact ⟨f,ht⟩
  refine ⟨Q,p,⟨total,onto,?_⟩,keys⟩
  intro f g a b fa gb
  refine ⟨(show a = b ↔ a.val = b.val from ⟨congrArg Subtype.val,Subtype.ext⟩).trans
      ((rp_kernel_l J V.zf.1 base h.map fa gb).trans ?_),
      (h.relation _ _ _ _ fa gb).trans ?_⟩
  · constructor
    · rintro ⟨C,hC,good⟩
      obtain ⟨D,hD,rfl⟩ := (full U C).mp hC
      refine ⟨D,hD,fun i hi => ?_⟩
      obtain_dep ⟨x,hx,fx,gx⟩ := good i.val (mem.mpr hi)
      let y : K.native_l.Domain := ⟨x,hx⟩
      exact ⟨y,y,(pair i y f.graph).mpr fx,(pair i y g.graph).mpr gx,rfl⟩
    · rintro ⟨C,hC,good⟩
      refine ⟨C.val,mem.mpr hC,fun i hi => ?_⟩
      obtain ⟨t,ht,rfl⟩ := (full C i).mp hi
      obtain_dep ⟨x,y,fx,gy,rfl⟩ := good t ht
      exact ⟨x.val,x.property,(pair t x f.graph).mp fx,(pair t x g.graph).mp gy⟩
  · constructor
    · rintro ⟨C,hC,good⟩
      obtain ⟨D,hD,rfl⟩ := (full U C).mp hC
      refine ⟨D,hD,fun i hi => ?_⟩
      obtain_dep ⟨x,hx,y,hy,fx,gy,xy⟩ := good i.val (mem.mpr hi)
      let a : K.native_l.Domain := ⟨x,hx⟩
      let b : K.native_l.Domain := ⟨y,hy⟩
      exact ⟨a,b,(pair i a f.graph).mpr fx,(pair i b g.graph).mpr gy,xy⟩
    · rintro ⟨C,hC,good⟩
      refine ⟨C.val,mem.mpr hC,fun i hi => ?_⟩
      obtain ⟨t,ht,rfl⟩ := (full C i).mp hi
      obtain_dep ⟨x,y,fx,gy,xy⟩ := good t ht
      exact_pack ⟨x.val,x.property,y.val,y.property,(pair t x f.graph).mp fx,(pair t y g.graph).mp gy,xy⟩

/-- 任意实际超幂图读出的结构与原类超幂同构。 -/
theorem gh_nu_iso_l {V : Mv_bg_m.{u}} (Q : V.world_m) {M : Structure.{u}} (Z : M.Models ZF)
    {D U : M.Domain} (s : FilterZF.IsFilter_d (ℳ := M) D U) {q : V.model.Domain}
    {key : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) D → V.model.Domain}
    (h : Mv_quotient_d Q q key (Nu_eq_d _ U) (Nu_mem_d _ U)) :
    let L := nu_structure_l (kp_pair_l (ZF.modelsKP Z)) s Z
    ∃ e : L.Domain → Q.native_l.Domain, Function.Injective e ∧ Function.Surjective e ∧
      (∀ x y, L.mem x y ↔ Q.native_l.mem (e x) (e y)) ∧
      ∀ f, V.model.PairMember V.pair_l (key f) (e (nu_class_l _ s f)).val q := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := nu_structure_l I s Z
  obtain_dep ⟨v,hv⟩ := Classical.axiomOfChoice h.total
  let e : L.Domain → Q.native_l.Domain := Quotient.lift v
    (fun a b hs => (h.atoms a b (v a) (v b) (hv a) (hv b)).1.mpr hs)
  refine ⟨e,?_,?_,?_,hv⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun f g eq => ?_)
    exact (nu_class_eq_l I s f g).mpr ((h.atoms f g (v f) (v g) (hv f) (hv g)).1.mp eq)
  · intro a
    obtain_dep ⟨f,fa⟩ := h.onto a
    exact ⟨nu_class_l I s f,(h.atoms f f (v f) a (hv f) fa).1.mpr (nu_eq_refl_l I s f)⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun f g => ?_)
    exact (h.atoms f g (v f) (v g) (hv f) (hv g)).2.symm

end YesMetaZFC.SetTheory.Multiverse
