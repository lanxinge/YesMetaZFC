import YesMetaZFC.Model.SetTheory.ReducedPower.RelationCopyPull
import YesMetaZFC.Model.SetTheory.Relations.BoundedRelativization
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 原超幂代表族的全覆盖检验 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Rc_graph0_d / rc_graph0_m (X R D t f g) in M using kp, kp.1 :=
  ⟪∀ s ∈ D, ∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(s,x,t) →
    (rd_entry0_sat_l(s,y,g) ↔ Rf_val0_d(X,R,x,y,f))⟫

theorem rc_graph0_delta_l {n} (X R D t f g : Term n) : (rc_graph0_m X R D t f g).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.iff (rd_entry0_delta_l ..) (rf_val0_delta_l ..)))))

variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

theorem rc_graph0_iff_l {X R D t f g : M.Domain} (ft : Fn0_d D X t) (fg : Fn0_d D X g) :
    Rc_graph0_d kp X R D t f g ↔ Rc_graph_d I X R t f g := by
  constructor
  · intro h s x y sx
    have a := ft.bound_l sx
    by_cases ym : M.mem y X
    · exact (h s a.1 x a.2 y ym sx).trans (rf_val0_iff_l kp)
    · exact iff_of_false (fun sy => ym (fg.bound_l sy).2) (fun v => ym (v.bounds_l I).2.1)
  · exact fun h s _ x _ y _ sx => (h s x y sx).trans (rf_val0_iff_l kp).symm

/-- 每个候选图来自原行，每个原行函数码也在同一候选族中有坐标图。 -/
set_predicate Rc_family0_d / rc_family0_m (X R D d t G) in M using kp, kp.1 :=
  ⟪(∀ g ∈ G, Fn0_d(D,X,g) ∧ ∃ f ∈ X, Rf_fun0_d(X,R,d,f) ∧ Rc_graph0_d(X,R,D,t,f,g)) ∧
    ∀ f ∈ X, Rf_fun0_d(X,R,d,f) → ∃ g ∈ G, Rc_graph0_d(X,R,D,t,f,g)⟫

theorem rc_family0_delta_l {n} (X R D d t G : Term n) : (rc_family0_m X R D d t G).IsDelta0 :=
  .conj (.forallMem _ (.conj (fn0_delta_l ..) (.existsMem _
    (.conj (rf_fun0_delta_l ..) (rc_graph0_delta_l ..)))))
    (.forallMem _ (.imp (rf_fun0_delta_l ..) (.existsMem _ (rc_graph0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem rc_family0_iff_l {X R D d t G : M.Domain} (nx : ∃ x, M.mem x X)
    (en : Extensional (smdl_structure_l J (R := R) nx))
    (ft : Fn0_d D X t) (dom : ∀ s x, Rd_entry_d s x t → Rd_entry_d x d R) :
    Rc_family0_d K X R D d t G ↔ Rc_family_d J X R D d t G := by
  constructor
  · intro h g
    refine ⟨fun hg => ?_,?_⟩
    · obtain_dep ⟨fg,f,_,ff,v⟩ := h.1 g hg
      exact ⟨fg,f,(rf_fun0_iff_l K).mp ff,(rc_graph0_iff_l K ft fg).mp v⟩
    · rintro ⟨fg,f,ff,v⟩
      obtain_dep ⟨p,hp,w⟩ := h.2 f (ff.mem_l J) ((rf_fun0_iff_l K).mpr ff)
      have fp := (h.1 p hp).1
      have eq := v.unique_l J Z.1 ft fg fp ((rc_graph0_iff_l K ft fp).mp w)
      exact eq.symm ▸ hp
  · intro h
    refine ⟨fun g hg => ?_,fun f hf ff => ?_⟩
    · obtain_dep ⟨fg,f,ff,v⟩ := (h g).mp hg
      exact ⟨fg,f,ff.mem_l J,(rf_fun0_iff_l K).mpr ff,(rc_graph0_iff_l K ft fg).mpr v⟩
    · have own := (rf_fun0_iff_l K).mp ff
      have hd : M.mem d X := by
        obtain_dep ⟨h,_,_⟩ := own
        exact h
      let a : (smdl_structure_l J (R := R) nx).Domain := ⟨d,hd⟩
      let b : (smdl_structure_l J (R := R) nx).Domain := ⟨f,hf⟩
      obtain_dep ⟨B,fn⟩ := (rf_fun_native_l J nx en a b).mp own
      obtain_dep ⟨g,fg,decode⟩ := smdl_function_l Z nx en a B b fn ft dom
      have v := (rc_graph_native_l J nx en ft fg b).mpr decode
      exact ⟨g,(h g).mpr ⟨fg,f,own,v⟩,(rc_graph0_iff_l K ft fg).mpr v⟩

/-- 原行的函数码子集通过实际解码图满射到全部代表。 -/
theorem rc_family0_countable_l {ω X R D d t G : M.Domain} (hw : M.IsOmega ω)
    (xs : M.CardinalLessOrEqual J X ω) (ft : Fn0_d D X t) (h : Rc_family0_d K X R D d t G) :
    M.CardinalLessOrEqual J G ω := by
  let ρ : Env M 3 := ⟨fun i => [X,R,d].get i,fun _ => X⟩
  let φ : UnarySchema 3 := {code := closedₛ rf_fun0_m (.bound 1) (.bound 2) (.bound 3) .newest}
  obtain_dep ⟨C,read⟩ := ZF.separation_exists_d Z φ ρ X
  have dom f : M.mem f C ↔ M.mem f X ∧ Rf_fun0_d K X R d f :=
    (read f).trans (and_congr_right fun _ => readₛ rf_fun0_sat_l K (ρ.push f) ..)
  let η : Env M 5 := ⟨fun i => [X,R,D,t,G].get i,fun _ => X⟩
  let ψ : BinarySchema 5 := {
    code := closedₛ .conj (.mem .newest (.bound 6))
      (rc_graph0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest) }
  have spec f g : ψ.denote η f g ↔ M.mem g G ∧ Rc_graph0_d K X R D t f g := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rc_graph0_sat_l K]
    rfl
  obtain_dep ⟨p,fn,entries⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ψ η (source := C) (target := G)
    (fun f fc => (h.2 f ((dom f).mp fc).1 ((dom f).mp fc).2).imp fun g h => (spec f g).mpr h)
    (fun f _ g q vg vq => by
      obtain_dep ⟨hg,vg⟩ := (spec f g).mp vg
      obtain_dep ⟨hq,vq⟩ := (spec f q).mp vq
      exact ((rc_graph0_iff_l K ft (h.1 g hg).1).mp vg).unique_l J Z.1 ft (h.1 g hg).1 (h.1 q hq).1
        ((rc_graph0_iff_l K ft (h.1 q hq).1).mp vq))
    (fun f g _ h => ((spec f g).mp h).1)
  obtain_dep ⟨i,inj⟩ := xs
  obtain_dep ⟨j,cut⟩ := ZF.exists_restriction Z J i C
  have ci : M.IsSetInjectionFromTo J j C ω := ⟨cut.isSetFunctionFromTo inj.1
    (fun f h => ((dom f).mp h).1),fun x y z xz yz => inj.2 x y z ((cut.2 x z).mp xz).2 ((cut.2 y z).mp yz).2⟩
  exact ZF.ordinal_image_bound_l J Z (hw.isOrdinal K) ⟨j,ci⟩ fn (fun g hg => by
    obtain_dep ⟨_,f,hf,ff,v⟩ := h.1 g hg
    have fc := (dom f).mpr ⟨hf,ff⟩
    exact ⟨f,fc,(entries f g).mpr ⟨fc,(spec f g).mpr ⟨hg,v⟩⟩⟩)

end YesMetaZFC.SetTheory.Internal
