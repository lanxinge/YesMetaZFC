import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

/-! # 可数传递覆盖及其计数图的截面闭性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}}

noncomputable def Kh_cover_closed_d (X ω D : M.Domain) : Prop :=
  ∀ T, M.mem T X → ∀ h, M.mem h X → ∀ x, M.mem x X →
    Kc_cover_d ω T h x → M.mem T D ∧ M.mem h D

noncomputable def kh_cover_closed_m {n} (w D : Term n) : Formula 1 n :=
  .forallE (.forallE (.forallE (.imp (kc_cover_m w.weaken.weaken.weaken (.bound 2) (.bound 1) .newest)
    (.conj (.mem (.bound 2) D.weaken.weaken.weaken) (.mem (.bound 1) D.weaken.weaken.weaken)))))

theorem kh_cover_closed_syntax_l {n} (w D : Term n) (hw : w.freeSupport = []) (hD : D.freeSupport = []) :
    (kh_cover_closed_m w D).FreeClosed := by
  have lift (a : Term n) (ha : a.freeSupport = []) : a.weaken.weaken.weaken.freeSupport = [] := by
    simpa only [Definitional.Term.freeSupport_weaken] using ha
  exact ⟨kc_cover_m_freeClosed _ _ _ _ (lift w hw) rfl rfl rfl,⟨rfl,lift D hD⟩,rfl,lift D hD⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem kh_cover_closed_relative_l (ext : Extensional M) {X : M.Domain} (tr : M.TransitiveSet X)
    (ne : Nonempty {a : M.Domain // M.mem a X})
    {n} (ρ : Env (rt_model_l X ne) n) (w D : Term n) :
    Formula.satisfies ρ (kh_cover_closed_m w D) ↔ Kh_cover_closed_d X (w.eval ρ).val (D.eval ρ).val := by
  let L := rt_model_l X ne
  have cover (T h x : L.Domain) : Formula.satisfies (((ρ.push T).push h).push x)
      (kc_cover_m w.weaken.weaken.weaken (.bound 2) (.bound 1) .newest) ↔
        Kc_cover_d (w.eval ρ).val T.val h.val x.val := by
    rw [rt_model_delta_l tr ne (kc_cover_delta_l ..)]
    rw [kc_cover_sat_l ext]
    simp only [@eval_image_env_l L M Subtype.val,Definitional.Term.eval_weaken,Definitional.Term.eval_newest,
      Term.eval_bound_zero_push,Term.eval_bound_one_push,Term.eval_bound_two_push]
  simp only [kh_cover_closed_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,cover,Kh_cover_closed_d,
    Definitional.Term.eval_weaken,Term.eval_bound_one_push,Term.eval_bound_two_push]
  exact ⟨fun h T tX e eX x xX c => h ⟨T,tX⟩ ⟨e,eX⟩ ⟨x,xX⟩ c,
    fun h T e x c => h T.val T.property e.val e.property x.val x.property c⟩

theorem kh_cover_closed_model_l {X a R : M.Domain} (src : Smem_d I a X R) (tr : M.TransitiveSet X)
    {n} (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) (w D : Term n) :
    Formula.satisfies ρ (kh_cover_closed_m w D) ↔ Kh_cover_closed_d X (w.eval ρ).val (D.eval ρ).val := by
  let ne : Nonempty {a : M.Domain // M.mem a X} := by
    obtain_dep ⟨a,ha⟩ := src.1.2.1
    exact ⟨⟨a,ha⟩⟩
  let η : Env (rt_model_l X ne) n := ⟨ρ.bound,ρ.free⟩
  rw [← smem_formula_l I src ne _ η]
  exact kh_cover_closed_relative_l Z.1 tr ne η w D

/-- 传递覆盖由到 ω 的计数单射控制遗传大小，计数图再由定义域和值域控制。 -/
theorem kh_cover_members_l {ω χ D T h x : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ)
    (wχ : M.mem ω χ) (hD : H_d I χ D) (cover : Kc_cover_d ω T h x) : M.mem T D ∧ M.mem h D := by
  have fn := fn0_function_l (ZF.modelsKP Z) cover.2.2.1
  have inj : M.IsSetInjective I h := fun a b i ai bi =>
    cover.2.2.2 a (fn.input_mem_of_pairMember ai) b (fn.input_mem_of_pairMember bi) i
      (fn.output_mem_of_pairMember ai) ai bi
  have tD := (hD T).mpr (ZF.hmem_of_subset_l I Z lim cover.1 (fun _ h => h) wχ ⟨h,fn,inj⟩)
  exact ⟨tD,kq_function_hmem_l Z hw lim wχ hD tD (ZF.h_ordinal_l I Z lim hD wχ) fn⟩

/-- 目标自己的 HC 以目标实际包含的传递覆盖和计数图为准。 -/
noncomputable def Kh_counted_in_d (Y ω x : M.Domain) : Prop :=
  ∃ T, M.mem T Y ∧ ∃ h, M.mem h Y ∧ Kc_cover_d ω T h x

theorem Kh_counted_in_d.mem_l {Y ω x : M.Domain} (tr : M.TransitiveSet Y) (h : Kh_counted_in_d Y ω x) :
    M.mem x Y := by
  obtain_dep ⟨T,tY,_,_,cover⟩ := h
  exact tr T tY x cover.2.1

theorem Kh_counted_in_d.transitive_l {Y ω x y : M.Domain}
    (h : Kh_counted_in_d Y ω x) (yx : M.mem y x) : Kh_counted_in_d Y ω y := by
  obtain_dep ⟨T,tY,f,fY,tr,xT,fn,inj⟩ := h
  exact_pack ⟨T,tY,f,fY,tr,tr x xT y yx,fn,inj⟩

/-- 实际传递行之间的初等映射固定源行内部 HC 的对象。 -/
theorem Kh_counted_in_d.fixed_l {ω X a R Y d S j x : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I d Y S) (map : Smap_d I ω a d X Y j)
    (wX : M.mem ω X) (hc : Kh_counted_in_d X ω x) : Rd_entry_d x x j := by
  obtain_dep ⟨T,tX,h,hX,cover⟩ := hc
  have fn := fn0_function_l (ZF.modelsKP Z) cover.2.2.1
  have inj : M.IsSetInjectionFromTo I h T ω := ⟨fn,fun a b i ai bi =>
    cover.2.2.2 a (fn.input_mem_of_pairMember ai) b (fn.input_mem_of_pairMember bi) i
      (fn.output_mem_of_pairMember ai) ai bi⟩
  obtain_dep ⟨_,fix,_⟩ := map.countable_fixed_l Z hw trX trY src dst wX tX cover.1 hX inj
  exact fix x cover.2.1

/-- 计数证书位于实际载体内，故沿任意成员满包含双向保持。 -/
theorem kh_counted_image_l {N : Structure.{v}} (ext : Extensional N) (ext' : Extensional M)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y) {D ω p : N.Domain} :
    Kh_counted_in_d D ω p ↔ Kh_counted_in_d (e D) (e ω) (e p) := by
  have cover (T h : N.Domain) : Kc_cover_d ω T h p ↔ Kc_cover_d (e ω) (e T) (e h) (e p) := by
    let ρ : Env N 4 := ⟨fun i => [ω,T,h,p].get i,fun _ => ω⟩
    exact (kc_cover_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l e ei ef (kc_cover_delta_l ..) ρ).trans
        (kc_cover_sat_l ext' (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  constructor
  · rintro ⟨T,TD,h,hD,c⟩
    exact ⟨e T,(ef D _).mpr ⟨T,TD,rfl⟩,e h,(ef D _).mpr ⟨h,hD,rfl⟩,(cover T h).mp c⟩
  · rintro ⟨T,TD,h,hD,c⟩
    obtain ⟨A,AD,rfl⟩ := (ef D T).mp TD
    obtain ⟨g,gD,rfl⟩ := (ef D h).mp hD
    exact ⟨A,AD,g,gD,(cover A g).mpr c⟩

/-- 迭代图运输同一截面的可数传递覆盖闭性。 -/
theorem kh_cover_closed_move_l {ω X a R Y d S j D E : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I d Y S) (map : Smap_d I ω a d X Y j)
    (ww : Rd_entry_d ω ω j) (de : Rd_entry_d D E j) : Kh_cover_closed_d X ω D ↔ Kh_cover_closed_d Y ω E := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 2 := ⟨Fin.cases ⟨ω,f.input_mem_of_pairMember ww⟩ (fun _ => ⟨D,f.input_mem_of_pairMember de⟩),
    fun _ => ⟨ω,f.input_mem_of_pairMember ww⟩⟩
  let σ : Env N 2 := ⟨Fin.cases ⟨ω,f.output_mem_of_pairMember ww⟩ (fun _ => ⟨E,f.output_mem_of_pairMember de⟩),
    fun _ => ⟨ω,f.output_mem_of_pairMember ww⟩⟩
  let φ : Formula 1 2 := kh_cover_closed_m (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := kh_cover_closed_syntax_l _ _ rfl rfl
  exact (kh_cover_closed_model_l Z src trX ρ (.bound 0) (.bound 1)).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map φ closed ρ σ (Fin.cases ww fun _ => de)).trans
      (kh_cover_closed_model_l Z dst trY σ (.bound 0) (.bound 1)))

/-- 大行中的每个实际可数传递覆盖也属于同一行的小遗传模型。 -/
theorem kh_small_counted_l {ω X a R Y e U j D₀ D₁ x : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I e Y U) (iterate : Smap_d I ω a e X Y j)
    (wX : M.mem ω X) (dj : Rd_entry_d D₀ D₁ j) (closed : Kh_cover_closed_d X ω D₀) :
    Kh_counted_in_d D₁ ω x ↔ Kh_counted_in_d Y ω x := by
  have wj := iterate.omega_l I Z hw trX trY src dst wX
  have target := (kh_cover_closed_move_l Z hw trX trY src dst iterate wj dj).mp closed
  have dY := iterate.1.1.output_mem_of_pairMember dj
  constructor
  · rintro ⟨T,tD,h,hD,c⟩
    exact ⟨T,trY D₁ dY T tD,h,trY D₁ dY h hD,c⟩
  · rintro ⟨T,tY,h,hY,c⟩
    obtain_dep ⟨tD,hD⟩ := target T tY h hY x (trY T tY x c.2.1) c
    exact ⟨T,tD,h,hD,c⟩

end YesMetaZFC.SetTheory.Pmax
