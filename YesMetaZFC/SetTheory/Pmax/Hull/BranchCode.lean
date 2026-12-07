import YesMetaZFC.SetTheory.Pmax.Hull.BranchSyntax
import YesMetaZFC.Model.SetTheory.Source.BinarySchemaCode

/-! # 类树分支模式的一阶集合检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 图的每一项都来自同一个内部程序和同一份参数赋值，图在载体外的值不参与检验。 -/
set_predicate Mb_def_rel_d / mb_def_rel_m (ω X R U) in M using I, Z.1 :=
  ⟪∃ E F n r i j f, Formula.satisfies_isFunctionSpace_iff(E,ω,X) ∧ sfm_sat_l(ω,n,F) ∧
    r ∈ n ∧ i ∈ ω ∧ j ∈ ω ∧ f ∈ E ∧
    ∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(x,y,U) ↔ sbin_sat_l(X,R,E,F,n,r,i,j,f,x,y)⟫

variable (ext : Extensional M) in
private set_predicate Mb_rel_comp_d / mb_rel_comp_m (S x y) in M using ext :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ rd_entry0_sat_l(x,y,S) ∨ rd_entry0_sat_l(y,x,S)⟫

variable (ext : Extensional M) in
set_predicate Mb_rel_levels_d / mb_rel_levels_m (X κ T S H) in M using ext :=
  ⟪(∀ x ∈ X, rd_entry0_sat_l(x,x,T) → ∃ i ∈ κ, rd_entry0_sat_l(x,i,H)) ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ κ,
      rd_entry0_sat_l(x,x,T) → rd_entry0_sat_l(y,y,T) → rd_entry0_sat_l(x,i,H) → rd_entry0_sat_l(y,i,H) →
      Mb_rel_comp_d(S,x,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate Mb_rel_chain_d / mb_rel_chain_m (X T S B) in M using (Extensional M) :=
  ⟪(∀ x ∈ B, x ∈ X ∧ rd_entry0_sat_l(x,x,T)) ∧ (∀ x ∈ B, ∀ y ∈ B, Mb_rel_comp_d(S,x,y)) ∧
    ∀ x ∈ X, rd_entry0_sat_l(x,x,T) → (∀ y ∈ B, Mb_rel_comp_d(S,x,y)) → x ∈ B⟫

/-- 同一载体上量化可定义节点类、比较关系和高度图，分支必须是载体的元素。 -/
set_predicate Mb_branch_code_d / mb_branch_code_m (ω X R κ) in M using Z, I, Z.1 :=
  ⟪∀ T S H, Mb_def_rel_d(ω,X,R,T) → Mb_def_rel_d(ω,X,R,S) → Mb_def_rel_d(ω,X,R,H) →
    Mb_rel_levels_d(X,κ,T,S,H) → ∃ B ∈ X, Mb_rel_chain_d(X,T,S,B)⟫

private theorem mb_rel_comp_delta_l {n} (S x y : Term n) : (mb_rel_comp_m S x y).IsDelta0 :=
  .disj (.atom ..) (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem mb_rel_levels_delta_l {n} (X k T S H : Term n) : (mb_rel_levels_m X k T S H).IsDelta0 :=
  .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (mb_rel_comp_delta_l ..) (.atom ..)))))))))

theorem mb_rel_chain_delta_l {n} (X T S B : Term n) : (mb_rel_chain_m X T S B).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (.forallMem _ (mb_rel_comp_delta_l ..)))
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (.forallMem _ (mb_rel_comp_delta_l ..)) (.mem ..)))))

/-- 对三张类树图，只需检查它们在载体平方上的实际限制。 -/
theorem mb_branch_typed_iff_l {ω X R κ E : M.Domain}
    (prod : M.IsCartesianProduct I E X X) (kX : M.MemberSubset κ X) :
    Mb_branch_code_d Z ω X R κ ↔
      ∀ T S H, M.MemberSubset T E → M.MemberSubset S E → M.MemberSubset H E →
        Mb_def_rel_d Z ω X R T → Mb_def_rel_d Z ω X R S → Mb_def_rel_d Z ω X R H →
        Mb_rel_levels_d X κ T S H → ∃ B, M.mem B X ∧ Mb_rel_chain_d X T S B := by
  refine ⟨fun h T S H _ _ _ => h T S H,?_⟩
  intro h T S H dt ds dh levels
  have cut (U : M.Domain) (d : Mb_def_rel_d Z ω X R U) :
      ∃ V, M.MemberSubset V E ∧ Mb_def_rel_d Z ω X R V ∧
        ∀ x, M.mem x X → ∀ y, M.mem y X → (Rd_entry_d x y V ↔ Rd_entry_d x y U) := by
    obtain_dep ⟨V,read⟩ := KP.intersection_exists_d K U E
    have eq x (hx : M.mem x X) y (hy : M.mem y X) : Rd_entry_d x y V ↔ Rd_entry_d x y U :=
      ⟨fun ⟨p,hp,pv⟩ => ⟨p,hp,((read p).mp pv).1⟩,
        fun ⟨p,hp,pu⟩ => ⟨p,hp,(read p).mpr ⟨pu,(prod p).mpr ⟨x,hx,y,hy,hp⟩⟩⟩⟩
    obtain_dep ⟨A,F,n,r,i,j,f,space,p,rn,iw,jw,fa,spec⟩ := d
    exact ⟨V,fun a ha => ((read a).mp ha).2,⟨A,F,n,r,i,j,f,space,p,rn,iw,jw,fa,
      fun x hx y hy => (eq x hx y hy).trans (spec x hx y hy)⟩,eq⟩
  obtain_dep ⟨T',tE,dt',et⟩ := cut T dt
  obtain_dep ⟨S',sE,ds',es⟩ := cut S ds
  obtain_dep ⟨H',hE,dh',eh⟩ := cut H dh
  have comp x (hx : M.mem x X) y (hy : M.mem y X) : Mb_rel_comp_d S' x y ↔ Mb_rel_comp_d S x y :=
    or_congr Iff.rfl (or_congr (es x hx y hy) (es y hy x hx))
  have count : Mb_rel_levels_d X κ T' S' H' := by
    refine ⟨fun x hx hT => ?_,fun x hx y hy i ik tx ty ix iy cs => ?_⟩
    · obtain_dep ⟨i,ik,ix⟩ := levels.1 x hx ((et x hx x hx).mp hT)
      exact ⟨i,ik,(eh x hx i (kX i ik)).mpr ix⟩
    · exact levels.2 x hx y hy i ik ((et x hx x hx).mp tx) ((et y hy y hy).mp ty)
        ((eh x hx i (kX i ik)).mp ix) ((eh y hy i (kX i ik)).mp iy) ((comp x hx y hy).mp cs)
  obtain_dep ⟨B,bX,hB⟩ := h T' S' H' tE sE hE dt' ds' dh' count
  refine ⟨B,bX,fun x xb => ?_,fun x xb y yb => ?_,fun x hx xt all => ?_⟩
  · obtain_dep ⟨hx,xt⟩ := hB.1 x xb
    exact ⟨hx,(et x hx x hx).mp xt⟩
  · exact (comp x (hB.1 x xb).1 y (hB.1 y yb).1).mp (hB.2.1 x xb y yb)
  · exact hB.2.2 x hx ((et x hx x hx).mpr xt)
      (fun y yb => (comp x hx y (hB.1 y yb).1).mpr (all y yb))

/-- 原二元公式在背景中分离出实际关系图，完整读取同一份公式参数。 -/
theorem mb_def_rel_l {ω c X R : M.Domain} (hw : M.IsOmega ω) (src : Smdl_d I c X R)
    {m} (ψ : BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.2.1) m) :
    ∃ U, Mb_def_rel_d Z ω X R U ∧ ∀ x y, Rd_entry_d x.val y.val U ↔ ψ.denote ρ x y := by
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨F,n,r,i,j,f,p,hr,hi,hj,hf,read⟩ := sbin_compile_l Z hw src space ψ ρ
  let η : Env M 9 := ⟨fun k => [X,R,E,F,n,r,i,j,f].get k,fun _ => X⟩
  let φ : BinarySchema 9 := {
    code := closedₛ sbin_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest }
  have sat x y : φ.denote η x y ↔ Sbin_d I X R E F n r i j f x y := readₛ sbin_sat_l I Z.1 ..
  obtain_dep ⟨U,_,u⟩ := ZF.exists_setRelationOn_of_denote Z I φ η X
  have edge x (hx : M.mem x X) y (hy : M.mem y X) : Rd_entry_d x y U ↔ Sbin_d I X R E F n r i j f x y :=
    (u x y).trans ⟨fun h => (sat x y).mp h.2.2,fun h => ⟨hx,hy,(sat x y).mpr h⟩⟩
  exact ⟨U,⟨E,F,n,r,i,j,f,space,p,hr,hi,hj,hf,edge⟩,fun x y =>
    (edge x.val x.property y.val y.property).trans (read x y)⟩

private theorem mb_def_rel_read_l (wf : WellFounded M.mem) {ω c X R U : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X) (u : Mb_def_rel_d Z ω X R U) :
    ∃ (m : Nat) (ψ : BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) m),
      ∀ x y, Rd_entry_d x.val y.val U ↔ ψ.denote ρ x y := by
  obtain_dep ⟨E,F,n,r,i,j,f,space,p,hr,hi,hj,hf,spec⟩ := u
  obtain_dep ⟨m,ψ,ρ,read⟩ := sbin_schema_l Z wf hw src.1 (rf_ext_mem_l I Z.1 tr src) space p hr hi hj hf
  exact ⟨m,ψ,ρ,fun x y => (spec x.val x.property y.val y.property).trans (read x y)⟩

/-- 用同一成员码比较图的高度检查及极大链检查与原生模式。 -/
private theorem mb_rel_read_l {c X R κ T S H : M.Domain} (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) (kX : M.mem κ X) {m}
    (t : UnarySchema m) (s h : BinarySchema m) (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) m)
    (node : ∀ x, Rd_entry_d x.val x.val T ↔ t.denote ρ x)
    (rel : ∀ x y, Rd_entry_d x.val y.val S ↔ s.denote ρ x y)
    (height : ∀ x y, Rd_entry_d x.val y.val H ↔ h.denote ρ x y) :
    (Mb_rel_levels_d X κ T S H ↔ Mb_class_levels_d t s h ρ ⟨κ,kX⟩) ∧
    ∀ B : (smdl_structure_l I (R := R) src.1.2.1).Domain,
      Mb_rel_chain_d X T S B.val ↔ Mb_class_chain_d t s ρ B := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨κ,kX⟩
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have eq (x y : L.Domain) : x.val = y.val ↔ x = y := ⟨Subtype.ext,congrArg Subtype.val⟩
  have comp (x y : L.Domain) : Mb_rel_comp_d S x.val y.val ↔ Mb_class_comp_d s ρ x y :=
    or_congr (eq x y) (or_congr (rel x y) (rel y x))
  constructor
  · constructor
    · rintro ⟨hit,single⟩
      refine ⟨fun x hx => ?_,fun x y i ik hx hy xi yi xy => ?_⟩
      · obtain_dep ⟨i,ik,xi⟩ := hit x.val x.property ((node x).mpr hx)
        let i₀ : L.Domain := ⟨i,tr κ kX i ik⟩
        exact ⟨i₀,(mem i₀ k).mpr ik,(height x i₀).mp xi⟩
      · exact (eq x y).mp (single x.val x.property y.val y.property i.val ((mem i k).mp ik)
          ((node x).mpr hx) ((node y).mpr hy) ((height x i).mpr xi) ((height y i).mpr yi) ((comp x y).mpr xy))
    · rintro ⟨hit,single⟩
      refine ⟨fun x xX hx => ?_,fun x xX y yX i ik hx hy xi yi xy => ?_⟩
      · obtain_dep ⟨i,ik,xi⟩ := hit ⟨x,xX⟩ ((node ⟨x,xX⟩).mp hx)
        exact ⟨i.val,(mem i k).mp ik,(height ⟨x,xX⟩ i).mpr xi⟩
      · let x₀ : L.Domain := ⟨x,xX⟩
        let y₀ : L.Domain := ⟨y,yX⟩
        let i₀ : L.Domain := ⟨i,tr κ kX i ik⟩
        exact (eq x₀ y₀).mpr (single x₀ y₀ i₀ ((mem i₀ k).mpr ik)
          ((node x₀).mp hx) ((node y₀).mp hy) ((height x₀ i₀).mp xi) ((height y₀ i₀).mp yi) ((comp x₀ y₀).mp xy))
  · intro B
    constructor
    · rintro ⟨sub,chain,max⟩
      refine ⟨fun x xb => (node x).mp (sub x.val ((mem x B).mp xb)).2,
        fun x xb y yb => (comp x y).mp (chain x.val ((mem x B).mp xb) y.val ((mem y B).mp yb)),
        fun x tx hx => (mem x B).mpr (max x.val x.property ((node x).mpr tx) fun y yb => ?_)⟩
      let y₀ : L.Domain := ⟨y,tr B.val B.property y yb⟩
      exact (comp x y₀).mpr (hx y₀ ((mem y₀ B).mpr yb))
    · rintro ⟨sub,chain,max⟩
      refine ⟨fun x xb => ?_,fun x xb y yb => ?_,fun x xX tx hx => ?_⟩
      · let x₀ : L.Domain := ⟨x,tr B.val B.property x xb⟩
        exact ⟨x₀.property,(node x₀).mpr (sub x₀ ((mem x₀ B).mpr xb))⟩
      · let x₀ : L.Domain := ⟨x,tr B.val B.property x xb⟩
        let y₀ : L.Domain := ⟨y,tr B.val B.property y yb⟩
        exact (comp x₀ y₀).mpr (chain x₀ ((mem x₀ B).mpr xb) y₀ ((mem y₀ B).mpr yb))
      · let x₀ : L.Domain := ⟨x,xX⟩
        exact (mem x₀ B).mp (max x₀ ((node x₀).mp tx) fun y yb => (comp x₀ y).mp (hx y.val ((mem y B).mp yb)))

/-- 良基背景中，此一阶检验与原来的全部可定义类树分支模式等价。 -/
theorem mb_branch_code_iff_l (wf : WellFounded M.mem) {ω c X R κ : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X) (kX : M.mem κ X) :
    Mb_branch_code_d Z ω X R κ ↔ Mb_branch_schema_d (smdl_structure_l I (R := R) src.1.2.1) ⟨κ,kX⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  constructor
  · intro test m t s h ρ levels
    let t₂ : BinarySchema m := {
      code := t.code.reindex Fin.succ }
    obtain_dep ⟨T,dt,nt⟩ := mb_def_rel_l Z hw src.1 t₂ ρ
    obtain_dep ⟨S,ds,ns⟩ := mb_def_rel_l Z hw src.1 s ρ
    obtain_dep ⟨H,dh,nh⟩ := mb_def_rel_l Z hw src.1 h ρ
    have node (x : L.Domain) : Rd_entry_d x.val x.val T ↔ t.denote ρ x := by
      rw [nt, BinarySchema.denote_iff, UnarySchema.denote_iff]
      simp only [t₂, Definitional.ClosedFormula.erase_reindex]
      exact Formula.satisfies_rename ((ρ.push x).push x) Fin.succ t.code.erase
    obtain_dep ⟨read,chain⟩ := mb_rel_read_l Z src tr kX t s h ρ node ns nh
    obtain_dep ⟨B,bX,hB⟩ := test T S H dt ds dh (read.mpr levels)
    exact ⟨⟨B,bX⟩,(chain ⟨B,bX⟩).mp hB⟩
  · intro branch T S H dt ds dh levels
    obtain_dep ⟨a,t,ρ,nt⟩ := mb_def_rel_read_l Z wf hw src tr dt
    obtain_dep ⟨b,s,η,ns⟩ := mb_def_rel_read_l Z wf hw src tr ds
    obtain_dep ⟨d,h,ζ,nh⟩ := mb_def_rel_read_l Z wf hw src tr dh
    let ξ : Env L (a+b+d) := ⟨Fin.addCases (Fin.addCases ρ.bound η.bound) ζ.bound,ρ.free⟩
    let e₀ (i : Fin a) := (i.castAdd b).castAdd d
    let e₁ (i : Fin b) := (i.natAdd a).castAdd d
    let e₂ (i : Fin d) := i.natAdd (a+b)
    let t₀ : UnarySchema (a+b+d) := {
      code := closedₛ[binary_pred_closed_l t _ _ _ (fun _ => rfl) rfl rfl] binary_pred_m t (fun i => .bound (e₀ i).succ) .newest .newest }
    let s₀ : BinarySchema (a+b+d) := {
      code := closedₛ[binary_pred_closed_l s _ _ _ (fun _ => rfl) rfl rfl] binary_pred_m s (fun i => .bound (e₁ i).succ.succ) (.bound 1) .newest }
    let h₀ : BinarySchema (a+b+d) := {
      code := closedₛ[binary_pred_closed_l h _ _ _ (fun _ => rfl) rfl rfl] binary_pred_m h (fun i => .bound (e₂ i).succ.succ) (.bound 1) .newest }
    have node (x : L.Domain) : Rd_entry_d x.val x.val T ↔ t₀.denote ξ x := by
      apply (nt x x).trans
      symm
      simp only [schema_read, t₀, binary_pred_sat_l]
      apply Iff.of_eq
      apply congrArg (Definitional.ClosedFormula.denote (M := L) t.code)
      exact funext (Fin.cases rfl (Fin.cases rfl fun i => by
        change ξ.bound (e₀ i) = ρ.bound i
        simp only [ξ,e₀,Fin.addCases_left]))
    have rel (x y : L.Domain) : Rd_entry_d x.val y.val S ↔ s₀.denote ξ x y := by
      apply (ns x y).trans
      symm
      simp only [schema_read, s₀, binary_pred_sat_l]
      apply Iff.of_eq
      apply congrArg (Definitional.ClosedFormula.denote (M := L) s.code)
      exact funext (Fin.cases rfl (Fin.cases rfl fun i => by
        change ξ.bound (e₁ i) = η.bound i
        simp only [ξ,e₁,Fin.addCases_left,Fin.addCases_right]))
    have height (x y : L.Domain) : Rd_entry_d x.val y.val H ↔ h₀.denote ξ x y := by
      apply (nh x y).trans
      symm
      simp only [schema_read, h₀, binary_pred_sat_l]
      apply Iff.of_eq
      apply congrArg (Definitional.ClosedFormula.denote (M := L) h.code)
      exact funext (Fin.cases rfl (Fin.cases rfl fun i => by
        change ξ.bound (e₂ i) = ζ.bound i
        simp only [ξ,e₂,Fin.addCases_right]))
    obtain_dep ⟨read,chain⟩ := mb_rel_read_l Z src tr kX t₀ s₀ h₀ ξ node rel height
    obtain_dep ⟨B,hB⟩ := branch t₀ s₀ h₀ ξ (read.mp levels)
    exact ⟨B.val,B.property,(chain B).mpr hB⟩

end YesMetaZFC.SetTheory.Pmax
