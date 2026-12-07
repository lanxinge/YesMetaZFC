import YesMetaZFC.Model.SetTheory.Source.BinarySchemaCode
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import YesMetaZFC.SetTheory.KP.Transitive
import YesMetaZFC.Model.SetTheory.Embedding.Relative

/-! # 用传递容器中的程序求值表达有界收集 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 容器包含所有参数的共同界和输入。程序只在容器自身上求值。 -/
set_predicate Sc_rel_value_d / sc_rel_value_m (ω F n r i j f P x U) in M using I, Z.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ x ∈ U ∧ P ⊆ U ∧ ∃ y ∈ U, ∃ c R E,
    Smem_d(c,U,R) ∧ Formula.satisfies_isFunctionSpace_iff(E,ω,U) ∧ f ∈ E ∧ sbin_sat_l(U,R,E,F,n,r,i,j,f,x,y)⟫

set_predicate Sc_rel_collect_d / sc_rel_collect_m (ω X) in M using Z, K, I, Z.1 :=
  ⟪∀ F n r i j f, sfm_sat_l(ω,n,F) → r ∈ n → i ∈ ω → j ∈ ω →
    ∀ P ∈ X, ∀ A ∈ X, fn0_sat_l(ω,P,f) →
    (∀ x ∈ A, ∃ U ∈ X, Sc_rel_value_d(ω,F,n,r,i,j,f,P,x,U)) →
    ∃ C ∈ X, ∀ x ∈ A, ∃ U ∈ C, Sc_rel_value_d(ω,F,n,r,i,j,f,P,x,U)⟫

/-- 内部的传递容器字段与背景的传递容器逐值相同。 -/
set_predicate Sc_trans_cover_d / sc_trans_cover_m (X) in M :=
  ⟪∀ a ∈ X, ∃ U ∈ X, Formula.satisfies_isTransitive_iff(U) ∧ a ∈ U⟫

open scoped Classical in
private theorem sc_rel_updates_l {ω W R E F n r i j f x y : M.Domain}
    (space : M.IsFunctionSpace I E ω W) (ff : M.mem f E) (hi : M.mem i ω) (hj : M.mem j ω)
    (xW : M.mem x W) (yW : M.mem y W) {d} (v a : Fin d → M.Domain)
    (edge : ∀ k, Rd_entry_d (v k) (a k) f) :
    ∃ h, M.mem h E ∧ (Sbin_d I W R E F n r i j f x y ↔ Ssat_d I W R E F n r h) ∧
      ∀ k, Rd_entry_d (v k) (if v k = j then y else if v k = i then x else a k) h := by
  classical
  obtain_dep ⟨g,u,fg⟩ := senv_update_exists_l I Z ((space f).mp ff) hi xW
  obtain_dep ⟨h,w,fh⟩ := senv_update_exists_l I Z fg hj yW
  refine ⟨h,(space h).mpr fh,sbin_value_l I Z.1 u w,fun k => ?_⟩
  by_cases ej : v k = j
  · rw [ite_eq_left ej]
    exact (w.2 _ _).mpr (.inl ⟨ej,rfl⟩)
  · by_cases ei : v k = i
    · rw [ite_eq_right ej,ite_eq_left ei]
      exact (w.2 _ _).mpr (.inr ⟨ej,(u.2 _ _).mpr (.inl ⟨ei,rfl⟩)⟩)
    · rw [ite_eq_right ej,ite_eq_right ei]
      exact (w.2 _ _).mpr (.inr ⟨ej,(u.2 _ _).mpr (.inr ⟨ei,edge k⟩)⟩)

theorem sc_trans_cover_of_kp_l (wf : WellFounded M.mem) {c X R : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) : Sc_trans_cover_d X := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have well : WellFounded L.mem := Subrelation.wf (fun h => (smem_member_l I src.1 src.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  have kpi : L.Models KPi := KPi.models_iff_l.mpr ⟨kp,fun _ _ s x => well.induction x s⟩
  intro a aX
  obtain_dep ⟨U,tu,au⟩ := KPi.transitive_cover_l kpi ⟨a,aX⟩
  let ρ : Env L 1 := ⟨fun _ => U,fun _ => U⟩
  have test := smem_delta_image_l I src tr (Formula.isTransitive_delta0 (.newest : Term 1)) ρ
  exact ⟨U.val,U.property,(Formula.satisfies_isTransitive_iff (image_env_l Subtype.val ρ) .newest).mp
    (test.mp ((Formula.satisfies_isTransitive_iff ρ .newest).mpr tu)),(smem_member_l I src.1 src.2 ⟨a,aX⟩ U).mp au⟩

/-- 在 KP 中，把任意原公式限制在实际传递容器上，只需有界收集来收集容器。 -/
theorem sc_rel_collect_of_kp_l (wf : WellFounded M.mem) {ω c X R : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP) : Sc_rel_collect_d Z ω X := by
  classical
  let L := smdl_structure_l I (R := R) src.1.2.1
  intro F n r i j f p hr hi hj P pX A aX ff total
  obtain_dep ⟨d,v,φ,_,vw,closed,read⟩ := sfm_decompile_l Z wf hw p hr
  have fn := fn0_function_l K ff
  obtain_dep ⟨a,values⟩ := Classical.axiomOfChoice (fun k : Fin d => fn.2.2 (v k) (vw k))
  let p₀ : L.Domain := ⟨P,pX⟩
  let A₀ : L.Domain := ⟨A,aX⟩
  let a₀ (k : Fin d) : L.Domain := ⟨a k,tr P pX _ (values k).1⟩
  let ρ : Env L (d+1) := ⟨Fin.lastCases p₀ a₀,fun _ => p₀⟩
  let e (k : Fin d) : Term (d+1+2+1) :=
    if v k = j then .newest else if v k = i then .bound 2 else .bound k.castSucc.succ.succ.succ
  have ec k : (e k).freeSupport = [] := by
    by_cases ej : v k = j
    · simp only [e,ite_eq_left ej]; rfl
    · by_cases ei : v k = i
      · simp only [e,ite_eq_right ej,ite_eq_left ei]; rfl
      · simp only [e,ite_eq_right ej,ite_eq_right ei]; rfl
  let ψ : Delta0BinarySchema (d+1) := {
    code := closedₛ[⟨Formula.isTransitive_freeClosed _ rfl,⟨rfl,rfl⟩,(fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => m.elim0) l) k),
      (Formula.existsMem_freeClosed _ _).mpr ⟨rfl,lr_rel_closed_l φ closed _ _ rfl ec⟩⟩] .conj (Formula.isTransitive .newest) (.conj (.mem (.bound 1) .newest)
      (.conj (Formula.subset (.bound (Fin.last d).succ.succ) .newest)
        (Formula.existsMem .newest (lr_rel_m φ (.bound 1) e))))
    delta0 := deltaₛ .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.conj (.atom ..) (.existsMem _ (lr_rel_delta_l ..)))) }
  have test (x U : L.Domain) : ψ.toBinarySchema.denote ρ x U ↔ Sc_rel_value_d Z ω F n r i j f P x.val U.val := by
    have form := smem_delta_image_l I src tr ψ.delta0 ((ρ.push x).push U)
    let η := image_env_l (M := L) (N := M) Subtype.val ((ρ.push x).push U)
    apply (BinarySchema.denote_iff ψ.toBinarySchema ρ x U).trans
    refine form.trans ?_
    change Formula.satisfies η ψ.code.erase ↔ _
    simp only [schema_read, ψ,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_subset_iff,Formula.satisfies_existsMem_iff]
    have pη : (Term.bound (Fin.last d).succ.succ).eval η = P := by
      change (ρ.bound (Fin.last d)).val = P
      exact congrArg (fun s : L.Domain => s.val) (Fin.lastCases_last (motive := fun _ => L.Domain) (last := p₀) (cast := a₀))
    rw [pη]
    change (M.TransitiveSet U.val ∧ M.mem x.val U.val ∧ M.MemberSubset P U.val ∧
      ∃ y, M.mem y U.val ∧ Formula.satisfies (η.push y) (lr_rel_m φ (.bound 1) e)) ↔ _
    refine and_congr_right fun tu => and_congr_right fun xu => and_congr_right fun sub => ?_
    have truth {y c S E} (yu : M.mem y U.val) (sm : Smem_d I c U.val S)
        (sp : M.IsFunctionSpace I E ω U.val) (fe : M.mem f E) :
        Sbin_d I U.val S E F n r i j f x.val y ↔ Formula.satisfies (η.push y) (lr_rel_m φ (.bound 1) e) := by
      let N := smdl_structure_l I (R := S) sm.1.2.1
      let b (k : Fin d) : N.Domain := if v k = j then ⟨y,yu⟩ else if v k = i then ⟨x.val,xu⟩
        else ⟨a k,sub _ (values k).1⟩
      let ξ : Env N d := ⟨b,fun _ => ⟨x.val,xu⟩⟩
      have vals k : (b k).val = (if v k = j then y else if v k = i then x.val else a k) := by
        exact (apply_ite (fun t : N.Domain => t.val) (v k = j) _ _).trans
          (congrArg (fun w => if v k = j then y else w)
            (apply_ite (fun t : N.Domain => t.val) (v k = i) _ _))
      have coords k : (e k).eval (η.push y) = (b k).val := by
        rw [vals k]
        by_cases ej : v k = j
        · simp only [e,ite_eq_left ej]; rfl
        · by_cases ei : v k = i
          · simp only [e,ite_eq_right ej,ite_eq_left ei]; rfl
          · simp only [e,ite_eq_right ej,ite_eq_right ei]
            change (ρ.bound k.castSucc).val = a k
            exact congrArg (fun s : L.Domain => s.val)
              (Fin.lastCases_castSucc (motive := fun _ => L.Domain) (last := p₀) (cast := a₀) k)
      obtain_dep ⟨g,ge,value,edges⟩ := sc_rel_updates_l Z sp fe hi hj xu yu v a (fun k => (values k).2)
      let nu : Nonempty {z // M.mem z U.val} := ⟨⟨x.val,xu⟩⟩
      exact value.trans ((read U.val S E c g sm.1 (rf_ext_mem_l I Z.1 tu sm) sp ge ξ
        (fun k => (vals k).symm ▸ edges k)).trans ((smem_formula_l I sm nu φ ⟨ξ.bound,ξ.free⟩).symm.trans
          (sc_relative_sat_l tu nu φ closed ⟨ξ.bound,ξ.free⟩ (η.push y) (.bound 1) e rfl coords).symm))
    constructor
    · rintro ⟨y,yu,ty⟩
      obtain_dep ⟨c,S,sm,rel⟩ := smdl_membership_l I Z ⟨x.val,xu⟩
      obtain_dep ⟨E,sp⟩ := ZF.exists_functionSpace Z I ω U.val
      have fe := (sp f).mpr (fn.mono_target_l I sub)
      exact_pack ⟨y,yu,c,S,E,⟨sm,rel⟩,sp,fe,(truth yu ⟨sm,rel⟩ sp fe).mpr ty⟩
    · rintro ⟨y,yu,c,S,E,sm,sp,fe,h⟩
      exact ⟨y,yu,(truth yu sm sp fe).mp h⟩
  have mem (x U : L.Domain) := smem_member_l I src.1 src.2 x U
  obtain ⟨C,hC⟩ := KP.collection_exists_d kp ψ ρ A₀ (fun x xa => by
    obtain_dep ⟨U,uX,h⟩ := total x.val ((mem x A₀).mp xa)
    exact ⟨⟨U,uX⟩,(test x ⟨U,uX⟩).mpr h⟩)
  refine ⟨C.val,C.property,fun x xa => ?_⟩
  let x₀ : L.Domain := ⟨x,tr A aX x xa⟩
  obtain_dep ⟨U,uC,h⟩ := hC x₀ ((mem x₀ A₀).mpr xa)
  exact ⟨U.val,(mem U C).mp uC,(test x₀ U).mp h⟩

/-- 收集到的传递容器取并，便给出原有界公式的真正见证界。 -/
theorem sc_rel_collect_schema_l {ω c X R : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (pair : ∀ a b, M.mem a X → M.mem b X → ∃ q, M.mem q X ∧ Pair_d M q a b)
    (union : ∀ a, M.mem a X → ∃ q, M.mem q X ∧ M.IsUnionOf q a)
    (cover : Sc_trans_cover_d X) (collect : Sc_rel_collect_d Z ω X)
    {m} (φ : Delta0BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) m)
    (A : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (total : ∀ x, (smdl_structure_l I (R := R) src.1.2.1).mem x A → ∃ y, φ.toBinarySchema.denote ρ x y) :
    ∃ C, ∀ x, (smdl_structure_l I (R := R) src.1.2.1).mem x A →
      ∃ y, (smdl_structure_l I (R := R) src.1.2.1).mem y C ∧ φ.toBinarySchema.denote ρ x y := by
  classical
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  have finite (l : List L.Domain) : ∃ P, M.mem P X ∧ M.mem A.val P ∧ ∀ x ∈ l, M.mem x.val P := by
    induction l with
    | nil =>
      obtain_dep ⟨P,pX,hP⟩ := pair A.val A.val A.property A.property
      exact ⟨P,pX,(hP _).mpr (.inl rfl),fun _ hx => (List.not_mem_nil hx).elim⟩
    | cons x l ih =>
      obtain_dep ⟨B,bX,aB,hB⟩ := ih
      obtain_dep ⟨S,sX,hS⟩ := pair x.val x.val x.property x.property
      obtain_dep ⟨T,tX,hT⟩ := pair B S bX sX
      obtain_dep ⟨P,pX,hP⟩ := union T tX
      have old z (zb : M.mem z B) : M.mem z P := (hP z).mpr ⟨B,(hT B).mpr (.inl rfl),zb⟩
      refine ⟨P,pX,old _ aB,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hP _).mpr ⟨S,(hT S).mpr (.inr rfl),(hS _).mpr (.inl rfl)⟩
      · exact old _ (hB y hy)
  obtain_dep ⟨P,pX,aP,params⟩ := finite (List.ofFn ρ.bound)
  have pP k : M.mem (ρ.bound k).val P := params (ρ.bound k) (List.mem_ofFn.mpr ⟨k,rfl⟩)
  obtain_dep ⟨_,n,F,r,v,prog,num,read⟩ := source_compile_l I Z hw φ.code.erase φ.code.closed
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l K (num i) (eq.symm ▸ num j))
  have vw k := num_mem_l Z.1 hw (num k)
  let i := v 1
  let j := v 0
  let a := fun k => (((ρ.push A).push A).bound k).val
  obtain_dep ⟨E,sp⟩ := ZF.exists_functionSpace Z I ω P
  obtain_dep ⟨f,fe,edges⟩ := senv_params_l I Z sp ⟨A.val,aP⟩ v a inj vw
    (Fin.cases aP (Fin.cases aP pP))
  have fn := (sp f).mp fe
  have truth {U S c₀ E₀ : M.Domain} (tu : M.TransitiveSet U)
      (sub : M.MemberSubset P U) (sm : Smem_d I c₀ U S) (sp₀ : M.IsFunctionSpace I E₀ ω U)
      (x y : L.Domain) (xu : M.mem x.val U) (yu : M.mem y.val U) :
      Sbin_d I U S E₀ F n r i j f x.val y.val ↔ φ.toBinarySchema.denote ρ x y := by
    let N := smdl_structure_l I (R := S) sm.1.2.1
    let σ : Env N m := ⟨fun k => ⟨(ρ.bound k).val,sub _ (pP k)⟩,fun _ => ⟨x.val,xu⟩⟩
    let η : Env N (m+2) := (σ.push ⟨x.val,xu⟩).push ⟨y.val,yu⟩
    let ζ : Env L (m+2) := (ρ.push x).push y
    obtain_dep ⟨g,ge,value,entry⟩ := sc_rel_updates_l Z (R := S) (F := F) (n := n) (r := r)
      sp₀ ((sp₀ f).mpr (fn.mono_target_l I sub))
      (vw 1) (vw 0) xu yu v a edges
    have coords k : Rd_entry_d (v k) (η.bound k).val g := by
      refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) k
      · have q := entry 0
        rw [ite_eq_left (show v 0 = j from rfl)] at q
        exact q
      · have ne : v 1 ≠ v 0 := fun e => Fin.succ_ne_zero (0 : Fin (m+1)) (inj e)
        have eq : (if v 1 = v 0 then y.val else if v 1 = v 1 then x.val else a 1) = x.val :=
          (ite_eq_right ne).trans (ite_eq_left rfl)
        exact eq ▸ entry 1
      · have n₀ : v t.succ.succ ≠ v 0 := fun e => Fin.succ_ne_zero _ (inj e)
        have n₁ : v t.succ.succ ≠ v 1 := fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp (inj e))
        have eq : (if v t.succ.succ = v 0 then y.val else if v t.succ.succ = v 1 then x.val else a t.succ.succ) =
            a t.succ.succ := (ite_eq_right n₀).trans (ite_eq_right n₁)
        change Rd_entry_d (v t.succ.succ) (a t.succ.succ) g
        exact eq ▸ entry t.succ.succ
    have same : (image_env_l (M := N) (N := M) Subtype.val η).bound = (image_env_l (M := L) (N := M) Subtype.val ζ).bound :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    apply Iff.trans _ (BinarySchema.denote_iff φ.toBinarySchema ρ x y).symm
    exact value.trans ((read U S sm.1.2.1 E₀ sp₀ g ge η coords).trans
      ((smem_delta_image_l I sm tu φ.delta0 η).trans ((Formula.closed_env_l φ.code.erase φ.code.closed same).trans
        (smem_delta_image_l I src tr φ.delta0 ζ).symm)))
  have witnesses x (xa : M.mem x A.val) : ∃ U, M.mem U X ∧ Sc_rel_value_d Z ω F n r i j f P x U := by
    let x₀ : L.Domain := ⟨x,tr A.val A.property x xa⟩
    obtain_dep ⟨y,hy⟩ := total x₀ ((mem x₀ A).mpr xa)
    obtain_dep ⟨B,bX,hB⟩ := pair x y.val x₀.property y.property
    obtain_dep ⟨T,tX,hT⟩ := pair B P bX pX
    obtain_dep ⟨U,uX,tu,tU⟩ := cover T tX
    have bU := tu T tU B ((hT B).mpr (.inl rfl))
    have pU := tu T tU P ((hT P).mpr (.inr rfl))
    have xu := tu B bU x ((hB x).mpr (.inl rfl))
    have yu := tu B bU y.val ((hB y.val).mpr (.inr rfl))
    obtain_dep ⟨c₀,S,sm,rel⟩ := smdl_membership_l I Z ⟨x,xu⟩
    obtain ⟨E₀,sp₀⟩ := ZF.exists_functionSpace Z I ω U
    exact_pack ⟨U,uX,tu,xu,tu P pU,y.val,yu,c₀,S,E₀,⟨sm,rel⟩,sp₀,(sp₀ f).mpr (fn.mono_target_l I (tu P pU)),
      (truth tu (tu P pU) ⟨sm,rel⟩ sp₀ x₀ y xu yu).mpr hy⟩
  obtain_dep ⟨C,cX,found⟩ := collect F n r i j f prog.2.1 prog.2.2 (vw 1) (vw 0)
    P pX A.val A.property (fn0_of_function_l K fn) witnesses
  obtain_dep ⟨B,bX,hB⟩ := union C cX
  let B₀ : L.Domain := ⟨B,bX⟩
  refine ⟨B₀,fun x xa => ?_⟩
  obtain_dep ⟨U,uC,tu,xu,sub,y,yu,c₀,S,E₀,sm,sp₀,_,h⟩ := found x.val ((mem x A).mp xa)
  have uX := tr C cX U uC
  let y₀ : L.Domain := ⟨y,tr U uX y yu⟩
  exact ⟨y₀,(mem y₀ B₀).mpr ((hB y).mpr ⟨U,uC,yu⟩),(truth tu sub sm sp₀ x y₀ xu yu).mp h⟩

end YesMetaZFC.SetTheory.Internal
