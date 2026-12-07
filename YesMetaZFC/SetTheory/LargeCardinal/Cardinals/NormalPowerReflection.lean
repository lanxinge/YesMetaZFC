import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPowerSections
import YesMetaZFC.Model.SetTheory.ReducedPower.FullEmbedding

/-! # 有限幂末坐标比较在真实旧模型中的读取 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 有限幂的组成赋值通过到整个阶段的初等图读取。 -/
theorem nm_power_formula_l (hZFC : M.Models ZFC)
    {ω D X W R c d G p C T Y y K j : M.Domain} (hw : M.IsOmega ω)
    (ultra : FilterZF.Maximal_d (ℳ := M) D W) (source : Smdl_d I c X R) (dst : Smdl_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X W R d G p C T)
    (target : Smap_d I ω d y C Y j) {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (f : Fin n → M.Domain)
    (η : Env (smdl_structure_l I (R := K) dst.2.1) n)
    (maps : ∀ i, ∃ b, Rd_entry_d (f i) b p ∧ Rd_entry_d b (η.bound i).val j) :
    Formula.satisfies η φ ↔ ∃ A, M.mem A W ∧ ∀ t, M.mem t A →
      ∃ ζ : Env (smdl_structure_l I (R := R) source.2.1) n,
        (∀ i, Rd_entry_d t (ζ.bound i).val (f i)) ∧ Formula.satisfies ζ φ := by
  obtain_dep ⟨b,read⟩ := Classical.axiomOfChoice maps
  obtain_dep ⟨a,ha⟩ := old.code.2.1
  let ρ : Env (smdl_structure_l I (R := T) old.code.2.1) n :=
    ⟨fun i => ⟨b i,old.map.projection.output_mem_of_pairMember (read i).1⟩,fun _ => ⟨a,ha⟩⟩
  exact (smap_source_l I Z hw old.code dst target φ closed ρ η (fun i => (read i).2)).symm.trans
    (rp_full_source_l hZFC hw ultra source old functions φ closed f ρ (fun i => (read i).1))

private noncomputable def nm_measure_atom_m {n : Nat} (b : Bool) (U f g : Term n) : Formula 1 n :=
  .existsMem U (.forallMem .newest (.existsE (.existsE (.conj
    (rd_entry0_m (.bound 2) (.bound 1) f.weaken.weaken.weaken.weaken)
    (.conj (rd_entry0_m (.bound 2) .newest g.weaken.weaken.weaken.weaken)
      (if b then Formula.extensionalEq (.bound 1) .newest else .mem (.bound 1) .newest))))))

private theorem nm_measure_atom_closed_l (b : Bool) :
    (nm_measure_atom_m b (.bound (2 : Fin 3)) (.bound 1) .newest).FreeClosed := by
  cases b <;> simp -implicitDefEqProofs [nm_measure_atom_m,Definitional.Formula.FreeClosed]

private theorem nm_measure_atom_read_l {X c R : M.Domain} (b : Bool) (tx : M.TransitiveSet X) (mx : Smem_d I c X R)
    (ρ : Env (smdl_structure_l I (R := R) mx.1.2.1) 3) :
    Formula.satisfies ρ (nm_measure_atom_m b (.bound 2) (.bound 1) .newest) ↔
      ∃ A, M.mem A (ρ.bound 2).val ∧ ∀ a, M.mem a A →
        Rp_atom_d I b X R (ρ.bound 1).val (ρ.bound 0).val a := by
  let H : Nonempty {x // M.mem x X} := ⟨ρ.bound 2⟩
  let η : Env (rt_model_l X H) 3 := ⟨ρ.bound,ρ.free⟩
  have entry (a x f : (rt_model_l X H).Domain) := rt_entry_l tx H Z.1 a x f
  have eq (x y : (rt_model_l X H).Domain) : x = y ↔ x.val = y.val := ⟨congrArg Subtype.val,Subtype.ext⟩
  refine (smem_formula_l I mx H _ η).symm.trans ?_
  have read : Formula.satisfies η (nm_measure_atom_m b (.bound 2) (.bound 1) .newest) ↔
      ∃ A : (rt_model_l X H).Domain, M.mem A.val (ρ.bound 2).val ∧ ∀ a : (rt_model_l X H).Domain,
        M.mem a.val A.val → ∃ x y : (rt_model_l X H).Domain,
          Rd_entry_d a.val x.val (ρ.bound 1).val ∧ Rd_entry_d a.val y.val (ρ.bound 0).val ∧
          (if b then x.val = y.val else M.mem x.val y.val) := by
    cases b <;> simp only [nm_measure_atom_m,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 tx H),rd_entry0_sat_l (rt_model_ext_l Z.1 tx H),
      Definitional.Term.eval_weaken,Bool.false_eq_true,ite_false,ite_true,entry,eq] <;> rfl
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨A,hA,read⟩
    refine ⟨A.val,hA,fun a ha => ?_⟩
    obtain_dep ⟨x,y,ax,ay,xy⟩ := read ⟨a,tx A.val A.property a ha⟩ ha
    refine_pack ⟨x.val,x.property,y.val,y.property,ax,ay,?_⟩
    cases b
    · exact (mx.2 x.val y.val).mpr ⟨x.property,y.property,xy⟩
    · exact xy
  · rintro ⟨A,hA,read⟩
    refine ⟨⟨A,tx (ρ.bound 2).val (ρ.bound 2).property A hA⟩,hA,fun a ha => ?_⟩
    obtain_dep ⟨x,hx,y,hy,ax,ay,xy⟩ := read a.val ha
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,ax,ay,?_⟩
    cases b
    · exact ((mx.2 x y).mp xy).2.2
    · exact xy

/-- 同一末坐标的两层测度比较，可在旧有限幂的真实传递坍塌中读取。
内层使用该旧幂的常值嵌入所得的测度像；两边的截面由原函数图给定。 -/
theorem nm_curry_reflect_l (hZFC : M.Models ZFC) (b : Bool)
    {ω κ U n m D E V W S X H R f g f' g' c d G p C T Y y K j u A B L U₁ F₁ G₁ : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (space : Fseq_space_d I ω κ S)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (v : Nm_power_d Z n D U V) (w : Nm_power_d Z m E U W)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X V R d G p C T)
    (collapse : Smap_d I ω d y C Y j)
    (ff : M.IsSetFunctionFromTo I f' D H) (fg : M.IsSetFunctionFromTo I g' D H) (owned : M.MemberSubset H X)
    (cf : ∀ s h, Rd_entry_d s h f' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h)
    (cg : ∀ s h, Rd_entry_d s h g' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X g s h)
    (uX : M.mem U X) (const : Rs_const_d D U u)
    (up : Rd_entry_d u A p) (fp : Rd_entry_d f' B p) (gp : Rd_entry_d g' L p)
    (uj : Rd_entry_d A U₁ j) (fj : Rd_entry_d B F₁ j) (gj : Rd_entry_d L G₁ j) :
    (∃ A, M.mem A W ∧ ∀ t, M.mem t A → Rp_atom_d I b X R f g t) ↔
      ∃ A, M.mem A U₁ ∧ ∀ a, M.mem a A → Rp_atom_d I b Y K F₁ G₁ a := by
  let kp := ZF.modelsKP Z
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn hd v
  let φ : Formula 1 3 := nm_measure_atom_m b (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := nm_measure_atom_closed_l b
  let row : Fin 3 → M.Domain := fun i => [g',f',u].get i
  let ρ : Env (smdl_structure_l I (R := T) old.code.2.1) 3 :=
    ⟨fun i => [⟨L,old.map.projection.output_mem_of_pairMember gp⟩,
      ⟨B,old.map.projection.output_mem_of_pairMember fp⟩,⟨A,old.map.projection.output_mem_of_pairMember up⟩].get i,
      fun _ => ⟨A,old.map.projection.output_mem_of_pairMember up⟩⟩
  let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 3 :=
    ⟨fun i => [⟨G₁,collapse.1.1.output_mem_of_pairMember gj⟩,
      ⟨F₁,collapse.1.1.output_mem_of_pairMember fj⟩,⟨U₁,collapse.1.1.output_mem_of_pairMember uj⟩].get i,
      fun _ => ⟨U₁,collapse.1.1.output_mem_of_pairMember uj⟩⟩
  have reps : ∀ i, Rd_entry_d (row i) (ρ.bound i).val p :=
    Fin.cases gp (Fin.cases fp (Fin.cases up (fun i => i.elim0)))
  have moved : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases gj (Fin.cases fj (Fin.cases uj (fun i => i.elim0)))
  have actual := (smap_source_l I Z hw old.code dst.1 collapse φ closed ρ η moved).trans
    (nm_measure_atom_read_l Z b ty dst η)
  refine (nm_curry_atom_l Z b hw hκ wκ measure hn hm space hd he v w ff fg cf cg).trans ?_
  refine Iff.trans ?_ ((rp_full_source_l hZFC hw ultra src.1 old functions φ closed row ρ reps).symm.trans actual)
  refine exists_congr fun Q => and_congr_right fun hQ => forall_congr' fun s => imp_congr_right fun hs => ?_
  constructor
  · rintro ⟨h,hh,k,hk,sh,sk,read⟩
    let ζ : Env (smdl_structure_l I (R := R) src.1.2.1) 3 :=
      ⟨fun i => [⟨k,owned k hk⟩,⟨h,owned h hh⟩,⟨U,uX⟩].get i,fun _ => ⟨U,uX⟩⟩
    exact ⟨ζ,Fin.cases sk (Fin.cases sh (Fin.cases (const s (ultra.1.1 Q hQ s hs)) (fun i => i.elim0))),
      (nm_measure_atom_read_l Z b tx src ζ).mpr read⟩
  · rintro ⟨ζ,values,read⟩
    have sh : Rd_entry_d s (ζ.bound 1).val f' := values 1
    have sk : Rd_entry_d s (ζ.bound 0).val g' := values 0
    have su : Rd_entry_d s (ζ.bound 2).val u := values 2
    have eq := (fn0_function_l kp (old.map.functions u (old.map.projection.input_mem_of_pairMember up))).1.2
      s (ζ.bound 2).val U su (const s (ultra.1.1 Q hQ s hs))
    exact_pack ⟨_,ff.output_mem_of_pairMember sh,_,fg.output_mem_of_pairMember sk,sh,sk,
      eq ▸ (nm_measure_atom_read_l Z b tx src ζ).mp read⟩

private noncomputable def nm_domain_m : Formula 1 2 := .conj (Formula.isFunction kpair_convention_l .newest)
  (Formula.isDomain kpair_convention_l (.bound 1) .newest)

private theorem nm_domain_read_l {X c R : M.Domain} (tx : M.TransitiveSet X) (mx : Smem_d I c X R)
    (ρ : Env (smdl_structure_l I (R := R) mx.1.2.1) 2) :
    Formula.satisfies ρ nm_domain_m ↔ Fn0_d (ρ.bound 1).val X (ρ.bound 0).val := by
  let kp := ZF.modelsKP Z
  let H : Nonempty {x // M.mem x X} := ⟨ρ.bound 1⟩
  let η : Env (rt_model_l X H) 2 := ⟨ρ.bound,ρ.free⟩
  refine (smem_formula_l I mx H _ η).symm.trans ?_
  have atom := and_congr (rt_function_formula_l tx H Z.1 (KP.exists_pair kp) η .newest)
    (rt_domain_formula_l tx H Z.1 (KP.exists_pair kp) η (.bound 1) .newest)
  simp only [nm_domain_m,Formula.satisfies_conj_iff]
  refine atom.trans ⟨fun ⟨h,d⟩ => fn0_of_function_l kp ⟨h,d,?_⟩,
    fun s => ⟨(fn0_function_l kp s).1,(fn0_function_l kp s).2.1⟩⟩
  intro a ha
  obtain_dep ⟨b,ab⟩ := (d a).mp ha
  exact ⟨b,(rd_entry_transitive_l tx (ρ.bound 0).property ab).2,ab⟩

/-- 在实际旧商里，定义域恰为常值临界点的像，当且仅当代表在旧测度
几乎处处是定义域为原临界点的函数。 -/
theorem nm_power_domain_l (hZFC : M.Models ZFC)
    {ω D X V R c d G p C T Y y K j κ u A f B κ₁ F₁ : M.Domain}
    (hw : M.IsOmega ω) (ultra : FilterZF.Maximal_d (ℳ := M) D V)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X V R d G p C T)
    (collapse : Smap_d I ω d y C Y j) (κX : M.mem κ X) (const : Rs_const_d D κ u)
    (up : Rd_entry_d u A p) (fp : Rd_entry_d f B p) (uj : Rd_entry_d A κ₁ j) (fj : Rd_entry_d B F₁ j) :
    Fn0_d κ₁ Y F₁ ↔ ∃ W, M.mem W V ∧ ∀ s, M.mem s W → ∃ F, Rd_entry_d s F f ∧ Fn0_d κ X F := by
  let kp := ZF.modelsKP Z
  have closed : nm_domain_m.FreeClosed := by
    simp -implicitDefEqProofs [nm_domain_m,Formula.isFunction,Formula.isDomain,
      Formula.isRelation,Formula.orderedPairMem,Definitional.Formula.FreeClosed]
  let row : Fin 2 → M.Domain := Fin.cases f (fun _ => u)
  let ρ : Env (smdl_structure_l I (R := T) old.code.2.1) 2 :=
    ⟨Fin.cases ⟨B,old.map.projection.output_mem_of_pairMember fp⟩
      (fun _ => ⟨A,old.map.projection.output_mem_of_pairMember up⟩),fun _ => ⟨A,old.map.projection.output_mem_of_pairMember up⟩⟩
  let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 2 :=
    ⟨Fin.cases ⟨F₁,collapse.1.1.output_mem_of_pairMember fj⟩
      (fun _ => ⟨κ₁,collapse.1.1.output_mem_of_pairMember uj⟩),fun _ => ⟨κ₁,collapse.1.1.output_mem_of_pairMember uj⟩⟩
  have real := (smap_source_l I Z hw old.code dst.1 collapse nm_domain_m closed ρ η (Fin.cases fj (fun _ => uj))).trans
    (nm_domain_read_l Z ty dst η)
  refine real.symm.trans ((rp_full_source_l hZFC hw ultra src.1 old functions nm_domain_m closed row ρ
    (Fin.cases fp (fun _ => up))).trans ?_)
  refine exists_congr fun W => and_congr_right fun hW => forall_congr' fun s => imp_congr_right fun hs => ?_
  have su := const s (ultra.1.1 W hW s hs)
  constructor
  · rintro ⟨ζ,val,sat⟩
    have us : Rd_entry_d s (ζ.bound 1).val u := val 1
    have eq := (fn0_function_l kp (old.map.functions u (old.map.projection.input_mem_of_pairMember up))).1.2
      s (ζ.bound 1).val κ us su
    exact ⟨_,val 0,eq ▸ (nm_domain_read_l Z tx src ζ).mp sat⟩
  · rintro ⟨F,sF,hF⟩
    have FX := (old.map.functions f (old.map.projection.input_mem_of_pairMember fp) |>.bound_l sF).2
    let ζ : Env (smdl_structure_l I (R := R) src.1.2.1) 2 := ⟨Fin.cases ⟨F,FX⟩ (fun _ => ⟨κ,κX⟩),fun _ => ⟨κ,κX⟩⟩
    exact ⟨ζ,Fin.cases sF (fun _ => su),(nm_domain_read_l Z tx src ζ).mpr hF⟩

/-- 旧阶段中的子集参数在任意覆盖它的有限图上几乎处处取原临界点的子集。 -/
theorem nm_power_subset_l (hZFC : M.Models ZFC)
    {ω D X W R c d G p C T Y y K j κ u A f B κ₁ x₁ : M.Domain}
    (hw : M.IsOmega ω) (ultra : FilterZF.Maximal_d (ℳ := M) D W)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X W R d G p C T)
    (target : Smap_d I ω d y C Y j) (const : Rs_const_d D κ u)
    (up : Rd_entry_d u A p) (fp : Rd_entry_d f B p) (uj : Rd_entry_d A κ₁ j) (fj : Rd_entry_d B x₁ j)
    (sub : M.MemberSubset x₁ κ₁) :
    ∃ H, M.mem H W ∧ ∀ s, M.mem s H → ∃ a, Rd_entry_d s a f ∧ M.MemberSubset a κ := by
  let kp := ZF.modelsKP Z
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Formula.subset,Definitional.Formula.FreeClosed]
  have delta : φ.IsDelta0 := .atom _ _ _
  let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 2 :=
    ⟨Fin.cases ⟨x₁,target.1.1.output_mem_of_pairMember fj⟩ (fun _ => ⟨κ₁,target.1.1.output_mem_of_pairMember uj⟩),
      fun _ => ⟨κ₁,target.1.1.output_mem_of_pairMember uj⟩⟩
  have sat : Formula.satisfies η φ := (smem_delta_image_l I dst ty delta η).mpr
    ((Formula.satisfies_subset_iff ..).mpr sub)
  obtain_dep ⟨H,hH,read⟩ := (nm_power_formula_l Z hZFC hw ultra src.1 dst.1 functions old target φ closed
    (Fin.cases f (fun _ => u)) η (Fin.cases ⟨B,fp,fj⟩ (fun _ => ⟨A,up,uj⟩))).mp sat
  refine ⟨H,hH,fun s hs => ?_⟩
  obtain_dep ⟨ζ,rows,truth⟩ := read s hs
  have b : Rd_entry_d s (ζ.bound 1).val u := rows 1
  have eq := (fn0_function_l kp (old.map.functions u (old.map.projection.input_mem_of_pairMember up))).1.2
    s (ζ.bound 1).val κ b (const s (ultra.1.1 H hH s hs))
  have basis : M.MemberSubset (ζ.bound 0).val (ζ.bound 1).val :=
    (Formula.satisfies_subset_iff ..).mp ((smem_delta_image_l I src tx delta ζ).mp truth)
  exact ⟨_,rows 0,eq ▸ basis⟩

/-- 旧测度几乎处处的常值截面，在真实旧坍塌中仍是同一个常值函数。 -/
theorem nm_power_constant_l (hZFC : M.Models ZFC)
    {ω D X V R c d G p C T Y y K j κ u A f B g L κ₁ x₁ h₁ : M.Domain}
    (hw : M.IsOmega ω) (ultra : FilterZF.Maximal_d (ℳ := M) D V)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X V R d G p C T)
    (collapse : Smap_d I ω d y C Y j) (κX : M.mem κ X) (const : Rs_const_d D κ u)
    (up : Rd_entry_d u A p) (fp : Rd_entry_d f B p) (gp : Rd_entry_d g L p)
    (uj : Rd_entry_d A κ₁ j) (fj : Rd_entry_d B x₁ j) (gj : Rd_entry_d L h₁ j)
    (holds : ∃ W, M.mem W V ∧ ∀ s, M.mem s W → ∃ x h, Rd_entry_d s x f ∧ Rd_entry_d s h g ∧ Rs_const_d κ x h) :
    Rs_const_d κ₁ x₁ h₁ := by
  let φ : Formula 1 3 := rs_const_m (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,rs_const_m]
  have delta : φ.IsDelta0 := .forallMem _ (rd_entry0_delta_l ..)
  let row : Fin 3 → M.Domain := fun i => [g,f,u].get i
  let ρ : Env (smdl_structure_l I (R := T) old.code.2.1) 3 :=
    ⟨fun i => [⟨L,old.map.projection.output_mem_of_pairMember gp⟩,
      ⟨B,old.map.projection.output_mem_of_pairMember fp⟩,⟨A,old.map.projection.output_mem_of_pairMember up⟩].get i,
      fun _ => ⟨A,old.map.projection.output_mem_of_pairMember up⟩⟩
  let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 3 :=
    ⟨fun i => [⟨h₁,collapse.1.1.output_mem_of_pairMember gj⟩,
      ⟨x₁,collapse.1.1.output_mem_of_pairMember fj⟩,⟨κ₁,collapse.1.1.output_mem_of_pairMember uj⟩].get i,
      fun _ => ⟨κ₁,collapse.1.1.output_mem_of_pairMember uj⟩⟩
  have reps : ∀ i, Rd_entry_d (row i) (ρ.bound i).val p := Fin.cases gp (Fin.cases fp (Fin.cases up (fun i => i.elim0)))
  have moved : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases gj (Fin.cases fj (Fin.cases uj (fun i => i.elim0)))
  have transfer := (smap_source_l I Z hw old.code dst.1 collapse φ closed ρ η moved).trans
    ((smem_delta_image_l I dst ty delta η).trans (rs_const_sat_l Z.1 ..))
  apply transfer.mp
  apply (rp_full_source_l hZFC hw ultra src.1 old functions φ closed row ρ reps).mpr
  obtain_dep ⟨W,hW,values⟩ := holds
  refine ⟨W,hW,fun s hs => ?_⟩
  obtain_dep ⟨x,h,sx,sh,c⟩ := values s hs
  have xX := (old.map.functions f (old.map.projection.input_mem_of_pairMember fp) |>.bound_l sx).2
  have hX := (old.map.functions g (old.map.projection.input_mem_of_pairMember gp) |>.bound_l sh).2
  let ζ : Env (smdl_structure_l I (R := R) src.1.2.1) 3 :=
    ⟨fun i => [⟨h,hX⟩,⟨x,xX⟩,⟨κ,κX⟩].get i,fun _ => ⟨κ,κX⟩⟩
  exact ⟨ζ,Fin.cases sh (Fin.cases sx (Fin.cases (const s (ultra.1.1 W hW s hs)) (fun i => i.elim0))),
    (smem_delta_image_l I src tx delta ζ).mpr ((rs_const_sat_l Z.1 ..).mpr c)⟩

/-- 同一有限分量的逐点求值沿它到传递模型的初等图读取。 -/
theorem nm_power_eval_l (hZFC : M.Models ZFC)
    {ω D X W R c d G p C T Y k K j f g h a b v x y z : M.Domain}
    (hw : M.IsOmega ω) (ultra : FilterZF.Maximal_d (ℳ := M) D W)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I k Y K)
    (functions : M.IsFunctionSpace I G D X) (model : Rp_model_d I D X W R d G p C T)
    (target : Smap_d I ω d k C Y j)
    (fp : Rd_entry_d f a p) (gp : Rd_entry_d g b p) (hp : Rd_entry_d h v p)
    (ax : Rd_entry_d a x j) (by₀ : Rd_entry_d b y j) (vz : Rd_entry_d v z j)
    (point : ∀ s, M.mem s D → ∃ u v w, Rd_entry_d s u f ∧ Rd_entry_d s v g ∧ Rd_entry_d s w h ∧ Rd_entry_d u v w) :
    Rd_entry_d x y z := by
  let φ : Formula 1 3 := rd_entry0_m (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have delta : φ.IsDelta0 := rd_entry0_delta_l ..
  let row : Fin 3 → M.Domain := Fin.cases h (Fin.cases g (fun _ => f))
  let ρ : Env (smdl_structure_l I (R := T) model.code.2.1) 3 :=
    ⟨Fin.cases ⟨v,model.map.projection.output_mem_of_pairMember hp⟩
      (Fin.cases ⟨b,model.map.projection.output_mem_of_pairMember gp⟩
        (fun _ => ⟨a,model.map.projection.output_mem_of_pairMember fp⟩)),fun _ => ⟨a,model.map.projection.output_mem_of_pairMember fp⟩⟩
  let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 3 :=
    ⟨Fin.cases ⟨z,target.1.1.output_mem_of_pairMember vz⟩
      (Fin.cases ⟨y,target.1.1.output_mem_of_pairMember by₀⟩
        (fun _ => ⟨x,target.1.1.output_mem_of_pairMember ax⟩)),fun _ => ⟨x,target.1.1.output_mem_of_pairMember ax⟩⟩
  have read := (smap_source_l I Z hw model.code dst.1 target φ closed ρ η (Fin.cases vz (Fin.cases by₀ (fun _ => ax)))).trans
    ((smem_delta_image_l I dst ty delta η).trans (rd_entry0_sat_l Z.1 ..))
  apply read.mp
  apply (rp_full_source_l hZFC hw ultra src.1 model functions φ closed row ρ (Fin.cases hp (Fin.cases gp (fun _ => fp)))).mpr
  refine ⟨D,ultra.1.2.1,fun s hs => ?_⟩
  obtain_dep ⟨u,v,w,su,sv,sw,ev⟩ := point s hs
  have mem {i t e} (ie : Rd_entry_d i e p) (st : Rd_entry_d s t i) : M.mem t X :=
    ((model.map.functions i (model.map.projection.input_mem_of_pairMember ie)).bound_l st).2
  let ζ : Env (smdl_structure_l I (R := R) src.1.2.1) 3 :=
    ⟨Fin.cases ⟨w,mem hp sw⟩ (Fin.cases ⟨v,mem gp sv⟩ (fun _ => ⟨u,mem fp su⟩)),fun _ => ⟨u,mem fp su⟩⟩
  exact ⟨ζ,Fin.cases sw (Fin.cases sv (fun _ => su)),(smem_delta_image_l I src tx delta ζ).mpr ((rd_entry0_sat_l Z.1 ..).mpr ev)⟩

/-- 旧坍塌模型拥有的每个单坐标函数都来自后继元数上的真实代表。
只在旧测度忽略的点补值，因而所选代表仍回到原商元素。 -/
theorem nm_curry_represent_l (hZFC : M.Models ZFC)
    {ω κ n m D E X H V R c d G p C T Y y K j u A κ₁ F₁ : M.Domain}
    (hw : M.IsOmega ω) (hn : M.IsOrdinal n) (hm : M.SuccessorOf m n)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (ultra : FilterZF.Maximal_d (ℳ := M) D V) (hs : M.IsFunctionSpace I H κ X) (owned : M.MemberSubset H X)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X V R d G p C T)
    (collapse : Smap_d I ω d y C Y j) (bij : M.IsSetBijectionFromTo I j C Y)
    (κX : M.mem κ X) (const : Rs_const_d D κ u) (up : Rd_entry_d u A p) (uj : Rd_entry_d A κ₁ j)
    (FY : M.mem F₁ Y) (hf : Fn0_d κ₁ Y F₁) :
    ∃ f g B, Fn0_d E X f ∧ M.IsSetFunctionFromTo I g D H ∧ Rd_entry_d g B p ∧ Rd_entry_d B F₁ j ∧
      ∀ s h, Rd_entry_d s h g ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨B,hB,BF⟩ := bij.2 F₁ FY
  obtain_dep ⟨q,qp⟩ := (old.map.range B).mp hB
  obtain_dep ⟨W,hW,good⟩ := (nm_power_domain_l Z hZFC hw ultra tx src ty dst functions old collapse κX const up qp uj BF).mp hf
  have fq := fn0_function_l kp (old.map.functions q (old.map.projection.input_mem_of_pairMember qp))
  obtain_dep ⟨b,hb,_⟩ := ZF.exists_constantFunction Z I (source := κ) κX
  have bH := (hs b).mpr hb
  let ρ : Env M 3 := ⟨fun i => [b,H,q].get i,fun _ => b⟩
  let ψ : Formula 1 5 := .disj (.conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))
    (.conj (Formula.extensionalEq .newest (.bound 2))
      (.neg (Formula.existsMem (.bound 3) (rd_entry0_m (.bound 2) .newest (.bound 5)))))
  let φ : BinarySchema 3 := {code := closedₛ[by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed]] ψ}
  have read s h : φ.denote ρ s h ↔ (M.mem h H ∧ Rd_entry_d s h q) ∨
      (h = b ∧ ¬ ∃ v, M.mem v H ∧ Rd_entry_d s v q) := by
    simp only [φ,ψ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,fg,table⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := H) (by
    intro s _
    classical
    by_cases h : ∃ v, M.mem v H ∧ Rd_entry_d s v q
    · exact h.imp (fun _ hv => (read s _).mpr (Or.inl hv))
    · exact ⟨b,(read s b).mpr (Or.inr ⟨rfl,h⟩)⟩) (by
    intro s _ h v a c
    rcases (read s h).mp a with h' | h' <;> rcases (read s v).mp c with v' | v'
    · exact fq.1.2 s h v h'.2 v'.2
    · exact (v'.2 ⟨h,h'⟩).elim
    · exact (h'.2 ⟨v,v'⟩).elim
    · exact h'.1.trans v'.1.symm) (by
    intro s h _ a
    exact ((read s h).mp a).elim And.left (fun h => h.1.symm ▸ bH))
  have gG := (functions g).mpr (fg.mono_target_l I owned)
  obtain_dep ⟨B',_,gB⟩ := old.map.projection.2.2 g gG
  have same : B' = B := (rp_kernel_l I Z.1 ultra.1.base_l old.map gB qp).mpr ⟨W,hW,fun s sh => by
    obtain_dep ⟨h,qh,fh⟩ := good s sh
    have hH := (hs h).mpr (fn0_function_l kp fh)
    exact ⟨h,owned h hH,(table s h).mpr ⟨ultra.1.1 W hW s sh,(read s h).mpr (Or.inl ⟨hH,qh⟩)⟩,qh⟩⟩
  obtain_dep ⟨f,ff,split⟩ := nm_uncurry_l Z hn hm hd he fg hs
  exact_pack ⟨f,g,B,ff,fg,same ▸ gB,BF,split⟩

end YesMetaZFC.SetTheory.LargeCardinal
