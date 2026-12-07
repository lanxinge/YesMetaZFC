import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 传递源上由实际种子求值的正规超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原子真值集由旧模型分离，集合像在种子处的真假给出实际商上的原子。 -/
private theorem nm_seed_atoms_l {ω c d X R Y S j D D' a U f g y z : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (theory : Sc_theory_d I ω X R)
    (map : Smap_d I ω c d X Y j) (dd : Rd_entry_d D D' j) (ha : M.mem a D') (trace : Ed_filter_d I j a D U)
    (hf : Sfun_d X D f) (hg : Sfun_d X D g) (hy : Ee_value_d j a f y) (hz : Ee_value_d j a g z) :
    (Rp_eq_d X U f g ↔ y = z) ∧ (Rp_rel_d I X U R f g ↔ M.mem y z) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨fX,A,hA,ff⟩ := hf
  obtain_dep ⟨gX,B,hB,fg⟩ := hg
  obtain_dep ⟨A',_,aa⟩ := map.1.1.2.2 A hA
  obtain_dep ⟨B',_,bb⟩ := map.1.1.2.2 B hB
  obtain_dep ⟨f',jf,af⟩ := hy
  obtain_dep ⟨g',jg,ag⟩ := hz
  have ff' := (map.function_l Z hw tx ty src dst dd aa jf).mp ff
  have fg' := (map.function_l Z hw tx ty src dst dd bb jg).mp fg
  have atom (b : Bool) :
      (∃ V, M.mem V U ∧ ∀ v, M.mem v V → Rp_atom_d I b X R f g v) ↔ (if b then y = z else M.mem y z) := by
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ[by cases b <;> simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]]
        Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
            (if b then Formula.extensionalEq (.bound 1) .newest else .mem (.bound 1) .newest))))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
        (by cases b; exact .mem _ _; exact .atom _ _ _)))) }
    let ρ := (((⟨fun _ => A,fun _ => A⟩ : Env M 1).push B).push f).push g
    let η := (((⟨fun _ => A',fun _ => A'⟩ : Env M 1).push B').push f').push g'
    have read (ρ : Env M 4) v : φ.toUnarySchema.denote ρ v ↔ ∃ x, M.mem x (ρ.bound 3) ∧ ∃ t, M.mem t (ρ.bound 2) ∧
        Rd_entry_d v x (ρ.bound 1) ∧ Rd_entry_d v t (ρ.bound 0) ∧ (if b then x = t else M.mem x t) := by
      cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte, schema_eval, Formula.satisfies_existsMem_iff,
        Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1] <;> rfl
    have src₀ v : φ.toUnarySchema.denote ρ v ↔ Rp_atom_d I b X R f g v := by
      rw [read]
      constructor
      · rintro ⟨x,hx,t,ht,vf,vg,e⟩
        refine_pack ⟨x,tx A hA x hx,t,tx B hB t ht,vf,vg,?_⟩
        cases b
        · exact (src.2 x t).mpr ⟨tx A hA x hx,tx B hB t ht,e⟩
        · exact e
      · rintro ⟨x,_,t,_,vf,vg,e⟩
        refine_pack ⟨x,(ff.bound_l vf).2,t,(fg.bound_l vg).2,vf,vg,?_⟩
        cases b
        · exact ((src.2 x t).mp e).2.2
        · exact e
    obtain_dep ⟨T,tX,ts⟩ := sc_separate_source_l I Z hw tx src theory φ.toUnarySchema φ.delta0 ρ
      (Fin.cases gX (Fin.cases fX (Fin.cases hB (fun _ => hA)))) (map.1.1.input_mem_of_pairMember dd)
    obtain_dep ⟨T',_,tt⟩ := map.1.1.2.2 T tX
    let e : Fin 5 → Fin 7 := Fin.cases 0 (fun i => i.succ.succ.succ)
    let ψ : Formula 1 6 := Formula.forallMem .newest (.iff (.mem .newest (.bound 2)) (φ.code.erase.rename e))
    have env (ρ : Env M 4) T D v : (((ρ.push T).push D).push v).reindex e = ρ.push v := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    have sat (ρ : Env M 4) T D : Formula.satisfies ((ρ.push T).push D) ψ ↔
        ∀ v, M.mem v D → (M.mem v T ↔ φ.toUnarySchema.denote ρ v) := by
      simp only [ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
        Formula.satisfies_rename,env,UnarySchema.denote_iff]; rfl
    have tr := smap_delta_l I Z hw tx ty src dst map ψ
      (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed, φ.code.closed])
      (.forallMem _ (.iff (.mem _ _) (φ.delta0.rename_l e))) ((ρ.push T).push D) ((η.push T').push D')
      (Fin.cases dd (Fin.cases tt (Fin.cases jg (Fin.cases jf (Fin.cases bb (fun _ => aa))))))
    have atSeed := (sat η T' D').mp (tr.mp ((sat ρ T D).mpr fun v hv =>
      (ts v).trans (and_iff_right hv))) a ha
    have yes : M.mem T U ↔ (if b then y = z else M.mem y z) :=
      (ed_filter_member_l I map.1.1.1 trace (fun v hv => ((ts v).mp hv).1) tt).trans (atSeed.trans
        ((read η a).trans ⟨fun ⟨x,_,t,_,hx,ht,h⟩ =>
          (fn0_function_l kp ff').1.2 a x y hx af ▸ (fn0_function_l kp fg').1.2 a t z ht ag ▸ h,
          fun h => ⟨y,(ff'.bound_l af).2,z,(fg'.bound_l ag).2,af,ag,h⟩⟩))
    refine ⟨fun ⟨V,hV,v⟩ => yes.mp ?_,fun h => ⟨T,yes.mpr h,fun x hx => (src₀ x).mp ((ts x).mp hx).2⟩⟩
    obtain_dep ⟨vd,V',vv,av⟩ := (trace V).mp hV
    have vt := (map.subset_l Z hw tx ty src dst vv tt).mp fun x hx => (ts x).mpr ⟨vd x hx,(src₀ x).mpr (v x hx)⟩
    exact (trace T).mpr ⟨fun x hx => ((ts x).mp hx).1,T',tt,vt a av⟩
  exact ⟨(rp_atom_eq_l I (R := R)).symm.trans (atom true),atom false⟩

/-- 若同一后继的种子求值覆盖目标，旧模型拥有的代表组成的超幂坍塌到该目标。
常值类的坍塌取值等于原后继映射。 -/
theorem nm_seed_collapse_l {ω c d X R Y S j D D' a U : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (theory : Sc_theory_d I ω X R)
    (map : Smap_d I ω c d X Y j) (dd : Rd_entry_d D D' j) (ha : M.mem a D') (base : FilterZF.Base_d D U)
    (trace : Ed_filter_d I j a D U)
    (generate : ∀ y, M.mem y Y → ∃ f, M.mem f X ∧ Fn0_d D X f ∧ Ee_value_d j a f y) :
    ∃ F c₀ p C T k, (∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d D X f) ∧ Rp_model_d I D X U R c₀ F p C T ∧
      Wc_iso_d C T Y k ∧ Wf_rel_d C T ∧ Smap_d I ω c₀ d C Y k ∧
      (∀ b y, Rd_entry_d b y k ↔ M.mem b C ∧ ∃ f, Rd_entry_d f b p ∧ Ee_value_d j a f y) ∧
      ∀ x f b y, Rs_const_d D x f → Rd_entry_d f b p → Rd_entry_d b y k → Rd_entry_d x y j := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have emb : Spred_emb_d I ω X o Y o j :=
    ⟨c,R,d,S,src.empty_pred_l I empty,dst.empty_pred_l I empty,map⟩
  obtain_dep ⟨y,hy⟩ := dst.1.2.1
  obtain_dep ⟨f,hf,ff,_⟩ := generate y hy
  obtain_dep ⟨F,fam⟩ := rp_family_exists_l kp D X X
  obtain_dep ⟨c₀,p,C,T,model⟩ := rp_model_exists_l I Z base (fun f hf => ((fam f).mp hf).2)
    ⟨f,(fam f).mpr ⟨hf,ff⟩⟩ R
  have sf f b (fb : Rd_entry_d f b p) :=
    let h := (fam f).mp (model.map.projection.input_mem_of_pairMember fb)
    sc_function_domain_l (theory.algebra_l I kp tx src) h.1 h.2
  have eval f b (fb : Rd_entry_d f b p) := ed_evaluation_l Z hw emb tx ty dd ha (sf f b fb)
  have atoms {f g b e y z} (fb : Rd_entry_d f b p) (ge : Rd_entry_d g e p) (fy : Ee_value_d j a f y)
      (gz : Ee_value_d j a g z) := nm_seed_atoms_l Z hw tx ty src dst theory map dd ha trace (sf f b fb) (sf g e ge) fy gz
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases j (fun _ => p)),fun _ => p⟩
  let φ : BinarySchema 3 := { code := closedₛ .existsE (.conj (rd_entry0_m .newest (.bound 2) (.bound 5))
    (ee_value_m (.bound 4) (.bound 3) .newest (.bound 1))) }
  have sat b y : φ.denote ρ b y ↔ ∃ f, Rd_entry_d f b p ∧ Ee_value_d j a f y := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,ee_value_sat_l Z.1]
    rfl
  obtain_dep ⟨k,fk,ks⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C) (target := Y) (by
    intro b hb
    obtain_dep ⟨f,fb⟩ := (model.map.range b).mp hb
    obtain_dep ⟨y,_,fy,_⟩ := eval f b fb
    exact ⟨y,(sat b y).mpr ⟨f,fb,fy⟩⟩) (by
    intro b _ y z by₀ bz
    obtain_dep ⟨f,fb,fy⟩ := (sat b y).mp by₀
    obtain_dep ⟨g,gb,gz⟩ := (sat b z).mp bz
    exact (atoms fb gb fy gz).1.mp ((rp_kernel_l I Z.1 base model.map fb gb).mp rfl)) (by
    intro b y _ h
    obtain_dep ⟨f,fb,fy⟩ := (sat b y).mp h
    obtain_dep ⟨z,hz,_,uniq⟩ := eval f b fb
    exact uniq y fy ▸ hz)
  have graph b y := (ks b y).trans (and_congr_right fun _ => sat b y)
  have iso : Wc_iso_d C T Y k := by
    refine ⟨ty,fn0_of_function_l kp fk,?_,?_,?_⟩
    · intro y hy
      obtain_dep ⟨f,hf,ff,fy⟩ := generate y hy
      obtain_dep ⟨b,hb,fb⟩ := model.map.projection.2.2 f ((fam f).mpr ⟨hf,ff⟩)
      exact ⟨b,hb,(graph b y).mpr ⟨hb,f,fb,fy⟩⟩
    · intro b _ e _ y _ by₀ ey
      obtain_dep ⟨_,f,fb,fy⟩ := (graph b y).mp by₀
      obtain_dep ⟨_,g,ge,gy⟩ := (graph e y).mp ey
      exact (rp_kernel_l I Z.1 base model.map fb ge).mpr ((atoms fb ge fy gy).1.mpr rfl)
    · intro b _ e _ y _ z _ by₀ ez
      obtain_dep ⟨_,f,fb,fy⟩ := (graph b y).mp by₀
      obtain_dep ⟨_,g,ge,gz⟩ := (graph e z).mp ez
      exact (model.relation f g b e fb ge).trans (atoms fb ge fy gz).2
  have elem := smap_of_iso_l I Z hw model.code dst.1 (iso.bijection_l kp) (fun b e y z by₀ ez =>
    (iso.member b (fk.input_mem_of_pairMember by₀) e (fk.input_mem_of_pairMember ez)
      y (fk.output_mem_of_pairMember by₀) z (fk.output_mem_of_pairMember ez) by₀ ez).trans
      ⟨fun h => (dst.2 y z).mpr ⟨fk.output_mem_of_pairMember by₀,fk.output_mem_of_pairMember ez,h⟩,fun h => ((dst.2 y z).mp h).2.2⟩)
  refine_pack ⟨F,c₀,p,C,T,k,fam,model,iso,iso.well_founded_l kp,elem,graph,?_⟩
  intro x f b y cf fb by₀
  have xX : M.mem x X := by
    have nD : ∃ v, M.mem v D := Classical.byContradiction fun h => by
      have em : ∀ v, ¬ M.mem v D := fun v hv => h ⟨v,hv⟩
      have empty' := ed_empty_l I Z hw emb tx ty dd
      exact empty'.mp em a ha
    obtain_dep ⟨v,hv⟩ := nD
    exact (model.map.functions f (model.map.projection.input_mem_of_pairMember fb)).bound_l (cf v hv) |>.2
  obtain_dep ⟨z,_,xz⟩ := map.1.1.2.2 x xX
  obtain_dep ⟨_,g,gb,gy⟩ := (graph b y).mp by₀
  obtain_dep ⟨v,_,fv,_⟩ := eval f b fb
  have eq := (atoms fb gb fv gy).1.mp ((rp_kernel_l I Z.1 base model.map fb gb).mp rfl)
  exact (ed_constant_value_l Z hw emb tx ty (map.1.1.input_mem_of_pairMember dd) (sf f b fb) cf xz (eq ▸ fv)).symm ▸ xz

end YesMetaZFC.SetTheory.LargeCardinal
