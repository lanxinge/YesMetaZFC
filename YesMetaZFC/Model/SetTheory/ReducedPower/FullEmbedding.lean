import YesMetaZFC.Model.SetTheory.ReducedPower.Los
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 完整函数族上任意关系的常值与投影初等性

把代表赋值转置成逐点赋值，再对真实内部代码应用 Łoś。源关系可以包含
外部集合谓词；完整函数族必须由实际闭性证明给出，不能替换原代表族。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel FilterZF
universe u
variable {M : Structure.{u}}

section Matrix
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem rp_matrix_l {ω D X G E a : M.Domain}
    (hG : M.IsFunctionSpace I G D X) (hE : M.IsFunctionSpace I E ω X)
    (ha : M.IsSetFunctionFromTo I a ω G) :
    ∃ V, M.IsSetFunctionFromTo I V D E ∧ ∀ v f, Rd_entry_d v f V → Rp_column_d I ω a v f := by
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push a).push E
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (rp_column_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 1) .newest) }
  have sat v f : φ.denote ρ v f ↔ M.mem f E ∧ Rp_column_d I ω a v f := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      rp_column_sat_l I hZF.1]; rfl
  obtain_dep ⟨V, hV, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := D) (target := E)
    (fun v hv => by
      obtain_dep ⟨f, hf, hc⟩ := rp_column_exists_l I hZF hG ha hv
      exact ⟨f, (sat v f).mpr ⟨(hE f).mpr (fn0_function_l (ZF.modelsKP hZF) hf), hc⟩⟩)
    (fun v _ f g hf hg => rp_column_unique_l I hZF.1 ha
      (fn0_of_function_l (ZF.modelsKP hZF) ((hE f).mp ((sat v f).mp hf).1))
      (fn0_of_function_l (ZF.modelsKP hZF) ((hE g).mp ((sat v g).mp hg).1))
      ((sat v f).mp hf).2 ((sat v g).mp hg).2)
    (fun v f _ hf => ((sat v f).mp hf).1)
  exact ⟨V, hV, fun v f hv => ((sat v f).mp ((spec v f).mp hv).2).2⟩

end Matrix
section Elementary
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 给定普通公式的实际代表图，在同一约化幂中读出逐点真值。
把有限参数表延拓，再转置成已有 Łoś 定理所用的赋值矩阵。 -/
theorem rp_full_source_l {ω D X U R c d G p C T : M.Domain}
    (hw : M.IsOmega ω) (ultra : Maximal_d (ℳ := M) D U) (source : Smdl_d I c X R)
    (model : Rp_model_d I D X U R d G p C T) (space : M.IsFunctionSpace I G D X)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (f : Fin n → M.Domain)
    (ρ : Env (smdl_structure_l I (R := T) model.code.2.1) n)
    (hf : ∀ i, Rd_entry_d (f i) (ρ.bound i).val p) :
    Formula.satisfies ρ φ ↔ ∃ A, M.mem A U ∧ ∀ t, M.mem t A →
      ∃ η : Env (smdl_structure_l I (R := R) source.2.1) n,
        (∀ i, Rd_entry_d t (η.bound i).val (f i)) ∧ Formula.satisfies η φ := by
  let kp := ZF.modelsKP hZF
  obtain_dep ⟨z,l,F,k,v,code,hv,compile⟩ := source_compile_l I hZF hw φ closed
  have hvω i := num_mem_l hZF.1 hw (hv i)
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l kp (hv i) (eq.symm ▸ hv j))
  obtain_dep ⟨K,hK⟩ := ZF.exists_functionSpace hZF I ω G
  have nonempty : ∃ f, M.mem f G := by
    obtain_dep ⟨a,ha⟩ := model.code.2.1
    obtain_dep ⟨f,fa⟩ := (model.map.range a).mp ha
    exact ⟨f,model.map.projection.input_mem_of_pairMember fa⟩
  obtain_dep ⟨g,hg,tab⟩ := senv_params_l I hZF hK nonempty v f inj hvω
    (fun i => model.map.projection.input_mem_of_pairMember (hf i))
  have fg := (hK g).mp hg
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace hZF I ω X
  obtain_dep ⟨V,hV,col⟩ := rp_matrix_l hZF space hE fg
  obtain_dep ⟨e,he,table⟩ := ZF.exists_compositionFunction hZF I fg model.map.projection
  have eval : Rp_eval_d I ω D p V e := by
    intro j hj
    obtain_dep ⟨g',hg',jg⟩ := fg.2.2 j hj
    obtain_dep ⟨b,_,gb⟩ := model.map.projection.2.2 g' hg'
    exact ⟨g',b,gb,(table j b).mpr ⟨hj,g',jg,gb⟩,fun t ht w tw x => (col t w tw j hj g' jg x).symm⟩
  obtain_dep ⟨A,hA⟩ := scode_exists_l I hZF hw
  obtain_dep ⟨B,hB⟩ := ZF.exists_functionSpace hZF I ω C
  have target := (satisfies_decode_l I hZF.1 model.code code hB).trans
    (compile C T model.code.2.1 B hB e ((hB e).mpr he) ρ
      (fun i => (table (v i) (ρ.bound i).val).mpr ⟨hvω i,f i,tab i,hf i⟩))
  refine target.symm.trans ((rp_satisfies_l I hZFC ultra model
    (fun f h => (space f).mpr (fn0_function_l kp h)) source hA hE hV he eval ((hA z).mpr ⟨l,F,k,code⟩)).trans ?_)
  refine exists_congr fun H => and_congr_right fun hH => forall_congr' fun t => imp_congr_right fun ht => ?_
  have td := ultra.1.1 H hH t ht
  obtain_dep ⟨w,hw,tw⟩ := hV.2.2 t td
  have rd i x := col t w tw (v i) (hvω i) (f i) (tab i) x
  have read (η : Env (smdl_structure_l I (R := R) source.2.1) n) (h : ∀ i, Rd_entry_d t (η.bound i).val (f i)) :=
    (satisfies_decode_l I hZF.1 source code hE).trans
      (compile X R source.2.1 E hE w hw η (fun i => (rd i _).mpr (h i)))
  constructor
  · rintro ⟨w',tw',sat⟩
    have eq := hV.1.2 t w' w tw' tw
    obtain_dep ⟨x,hx⟩ := source.2.1
    obtain_dep ⟨y,hy⟩ := Classical.axiomOfChoice (fun i => ((hE w).mp hw).2.2 (v i) (hvω i))
    let η : Env (smdl_structure_l I (R := R) source.2.1) n := ⟨fun i => ⟨y i,(hy i).1⟩,fun _ => ⟨x,hx⟩⟩
    have pt i := (rd i _).mp (hy i).2
    exact ⟨η,pt,(read η pt).mp (eq ▸ sat)⟩
  · rintro ⟨η,pt,sat⟩
    exact ⟨w,tw,(read η pt).mpr sat⟩

theorem rp_full_constant_l {ω D X U R c d G p C T j : M.Domain}
    (hω : M.IsOmega ω) (hU : Maximal_d (ℳ := M) D U) (hs : Smdl_d I c X R)
    (hm : Rp_model_d I D X U R d G p C T) (hG : ∀ f, Fn0_d D X f → M.mem f G)
    (hj : M.IsSetInjectionFromTo I j X C)
    (spec : ∀ x B, Rd_entry_d x B j ↔ M.mem x X ∧ ∃ f,
      M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p) : Smap_d I ω c d X C j := by
  obtain_dep ⟨A, hA⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  refine ⟨hj, A, hA, fun z f e hz hf he hfe => ?_⟩
  obtain_dep ⟨V, hV, vs⟩ := ZF.exists_constantFunction hZF I (source := D) ((hE f).mpr hf)
  have eval : Rp_eval_d I ω D p V e := by
    intro i hi
    obtain_dep ⟨x, hx, hix⟩ := hf.2.2 i hi
    obtain_dep ⟨B, _, hxB⟩ := hj.1.2.2 x hx
    obtain_dep ⟨_, g, hg, hc, hp⟩ := (spec x B).mp hxB
    refine ⟨g, B, hp, hfe i hi x B hix hxB, fun v hv w hvw y => ?_⟩
    have eq := ((vs v w).mp hvw).2
    subst w
    exact ⟨fun hgy => (fn0_function_l (ZF.modelsKP hZF) (hm.map.functions g hg)).1.2 v y x hgy (hc v hv) ▸ hix,
      fun hiy => hf.1.2 i y x hiy hix ▸ hc v hv⟩
  have los := rp_satisfies_l I hZFC hU hm hG hs hA hE hV he eval hz
  refine ⟨fun ht => los.mpr ⟨D, hU.1.2.1, fun v hv => ⟨f, (vs v f).mpr ⟨hv, rfl⟩, ht⟩⟩, fun ht => ?_⟩
  obtain_dep ⟨B, hB, hb⟩ := los.mp ht
  obtain_dep ⟨v, hv⟩ := hU.2.1 B hB
  obtain_dep ⟨g, hvg, ht⟩ := hb v hv
  exact ((vs v g).mp hvg).2 ▸ ht

/-- 完整代表族的常值初等嵌入及其精确图。 -/
theorem rp_full_diagonal_l {ω D X U R c d G p C T : M.Domain}
    (hw : M.IsOmega ω) (ultra : Maximal_d (ℳ := M) D U) (source : Smdl_d I c X R)
    (model : Rp_model_d I D X U R d G p C T) (space : M.IsFunctionSpace I G D X) :
    ∃ j, Smap_d I ω c d X C j ∧ ∀ x B, Rd_entry_d x B j ↔
      M.mem x X ∧ ∃ f, M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p := by
  let kp := ZF.modelsKP hZF
  have full f := (space f).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => D),fun _ => X⟩
  let φ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 2)) (rs_const_m (.bound 3) (.bound 1) .newest)}
  have sat x f : φ.denote ρ x f ↔ M.mem f G ∧ Rs_const_d D x f := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rs_const_sat_l hZF.1]
    rfl
  obtain_dep ⟨k,fk,read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := X) (target := G) (by
    intro x hx
    obtain_dep ⟨f,ff,rows⟩ := ZF.exists_constantFunction hZF I (source := D) hx
    exact ⟨f,(sat x f).mpr ⟨(space f).mpr ff,fun v hv => (rows v x).mpr ⟨hv,rfl⟩⟩⟩) (by
    intro x _ f g fx gx
    obtain_dep ⟨fG,fc⟩ := (sat x f).mp fx
    obtain_dep ⟨gG,gc⟩ := (sat x g).mp gx
    exact rs_const_unique_l hZF.1 ((full f).mp fG) ((full g).mp gG) fc gc)
    (fun x f _ h => ((sat x f).mp h).1)
  obtain_dep ⟨j,fj,comp⟩ := ZF.exists_compositionFunction hZF I fk model.map.projection
  have table x B : Rd_entry_d x B j ↔ M.mem x X ∧ ∃ f, M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p :=
    (comp x B).trans (and_congr_right fun hx => exists_congr fun f =>
      ⟨fun h => ⟨((sat x f).mp ((read x f).mp h.1).2).1,((sat x f).mp ((read x f).mp h.1).2).2,h.2⟩,
        fun ⟨fG,fc,fp⟩ => ⟨(read x f).mpr ⟨hx,(sat x f).mpr ⟨fG,fc⟩⟩,fp⟩⟩)
  have inj : M.IsSetInjectionFromTo I j X C := ⟨fj,fun x y B xB yB => by
    obtain_dep ⟨_,f,fG,fc,fp⟩ := (table x B).mp xB
    obtain_dep ⟨_,g,gG,gc,gp⟩ := (table y B).mp yB
    obtain_dep ⟨A,hA,eq⟩ := (rp_kernel_l I hZF.1 ultra.1.base_l model.map fp gp).mp rfl
    obtain_dep ⟨v,hv⟩ := ultra.2.1 A hA
    obtain_dep ⟨z,_,vf,vg⟩ := eq v hv
    have vd := ultra.1.1 A hA v hv
    exact ((space f).mp fG).1.2 v x z (fc v vd) vf |>.trans (((space g).mp gG).1.2 v z y vg (gc v vd))⟩
  exact ⟨j,rp_full_constant_l hZFC hw ultra source model (fun f => (full f).mpr) inj table,table⟩

theorem rp_full_embedding_l
    {ω X R s D E P Q U V t c d F G p q C N S T K j : M.Domain}
    (hω : M.IsOmega ω) (hs : Smdl_d I s X R) (hP : M.IsPowerSetOf P D)
    (hU : Maximal_d (ℳ := M) D U) (hV : Maximal_d (ℳ := M) E V) (ht : Push_d D E P Q U V t)
    (hp : Rp_model_d I D X U R c F p C S) (hq : Rp_model_d I E X V R d G q N T)
    (hF : ∀ f, Fn0_d D X f → M.mem f F) (hG : ∀ f, Fn0_d E X f → M.mem f G)
    (hK : M.IsSetFunctionFromTo I K F G) (hk : ∀ f g, Rd_entry_d f g K → Cp0_d E D X t f g)
    (hj : M.IsSetInjectionFromTo I j C N) (lift : Rp_lift_d I K p q j) : Smap_d I ω c d C N j := by
  obtain_dep ⟨A, hA⟩ := scode_exists_l I hZF hω
  obtain_dep ⟨H, hH⟩ := ZF.exists_functionSpace hZF I ω X
  refine ⟨hj, A, hA, fun z e₀ e₁ hz he₀ he₁ hh => ?_⟩
  obtain_dep ⟨a, ha, eval⟩ := rp_representatives_l I hZFC hp.map he₀
  have hF' : M.IsFunctionSpace I F D X := fun f =>
    ⟨fun hf => fn0_function_l (ZF.modelsKP hZF) (hp.map.functions f hf),
      fun hf => hF f (fn0_of_function_l (ZF.modelsKP hZF) hf)⟩
  obtain_dep ⟨W, hW, col⟩ := rp_matrix_l hZF hF' hH ha
  obtain_dep ⟨W', hW', comp⟩ := ZF.exists_compositionFunction hZF I (fn0_function_l (ZF.modelsKP hZF) ht.1) hW
  have r₀ : Rp_eval_d I ω D p W e₀ := by
    intro i hi
    obtain_dep ⟨f, hf, hif⟩ := ha.2.2 i hi
    obtain_dep ⟨B, _, hfB⟩ := hp.map.projection.2.2 f hf
    exact ⟨f, B, hfB, eval i hi f B hif hfB, fun v _ w hvw x => (col v w hvw i hi f hif x).symm⟩
  have r₁ : Rp_eval_d I ω E q W' e₁ := by
    intro i hi
    obtain_dep ⟨f, hf, hif⟩ := ha.2.2 i hi
    obtain_dep ⟨B, _, hfB⟩ := hp.map.projection.2.2 f hf
    obtain_dep ⟨g, hg, hfg⟩ := hK.2.2 f hf
    obtain_dep ⟨Z, _, hgZ⟩ := hq.map.projection.2.2 g hg
    refine ⟨g, Z, hgZ, hh i hi B Z (eval i hi f B hif hfB) (lift f g B Z hfg hfB hgZ), ?_⟩
    intro v _ w hvw x
    obtain_dep ⟨_, u, hvu, huw⟩ := (comp v w).mp hvw
    exact ((hk f g hfg).value_l ht.1 (hp.map.functions f hf) hvu).trans
      (col u w huw i hi f hif x).symm
  let ρ := (((⟨fun _ => W, fun _ => W⟩ : Env M 1).push ω).push s).push z
  let φ : UnarySchema 4 := {
    code := closedₛ .existsE (.conj (rd_entry_m (.bound 1) .newest (.bound 5))
      (satisfies_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 2) .newest)) }
  obtain_dep ⟨B, bs⟩ := ZF.separation_exists_d hZF φ ρ D
  have read v : M.mem v B ↔ M.mem v D ∧ ∃ f, Rd_entry_d v f W ∧ Satisfies_d I ω s z f := by
    simpa only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry_sat_l hZF.1, satisfies_sat_l I hZF.1] using! bs v
  obtain_dep ⟨B', _, pull, measure⟩ := ht.2 B ((hP B).mpr fun v hv => ((read v).mp hv).1)
  have read' v : M.mem v B' ↔ M.mem v E ∧ ∃ f, Rd_entry_d v f W' ∧ Satisfies_d I ω s z f := by
    refine (pull v).trans ⟨?_, ?_⟩
    · rintro ⟨hv, u, hu, hvu⟩
      obtain_dep ⟨_, f, huf, hf⟩ := (read u).mp hu
      exact ⟨hv, f, (comp v f).mpr ⟨hv, u, hvu, huf⟩, hf⟩
    · rintro ⟨hv, f, hvf, hf⟩
      obtain_dep ⟨_, u, hvu, huf⟩ := (comp v f).mp hvf
      exact ⟨hv, u, (read u).mpr ⟨(ht.1.bound_l hvu).2, f, huf, hf⟩, hvu⟩
  have truth {D U B : M.Domain} (hU : Maximal_d (ℳ := M) D U) (ψ : M.Domain → Prop)
      (read : ∀ v, M.mem v B ↔ M.mem v D ∧ ψ v) :
      M.mem B U ↔ ∃ Z, M.mem Z U ∧ ∀ v, M.mem v Z → ψ v := by
    refine ⟨fun h => ⟨B, h, fun v hv => ((read v).mp hv).2⟩, ?_⟩
    rintro ⟨Z, hz, hh⟩
    exact hU.1.2.2.1 Z B hz (fun v hv => (read v).mpr ⟨hU.1.1 Z hz v hv, hh v hv⟩)
      (fun v hv => ((read v).mp hv).1)
  have los₀ := rp_satisfies_l I hZFC hU hp hF hs hA hH hW he₀ r₀ hz
  have los₁ := rp_satisfies_l I hZFC hV hq hG hs hA hH hW' he₁ r₁ hz
  exact los₀.trans ((truth hU _ read).symm.trans (measure.symm.trans ((truth hV _ read').trans los₁.symm)))

end Elementary
end YesMetaZFC.SetTheory.Internal
