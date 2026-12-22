import YesMetaZFC.Model.SetTheory.Source.BinarySchemaCode
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis

/-! # 原生二元模式与实际公式码统一化 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 每个关于指定载体之子集的全定义关系公式都有一个实际选择图。 -/
noncomputable def Sc_uniform_schema_d (M : Structure.{u}) (D : M.Domain) : Prop :=
  ∀ {n} (φ : BinarySchema n) (ρ : Env M n) (A : M.Domain), M.MemberSubset A D →
    (∀ x, M.mem x A → ∃ y, φ.denote ρ x y) →
    ∃ B C, Fn0_d A C B ∧ ∀ x y, Rd_entry_d x y B → φ.denote ρ x y

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两个原程序的更新槽位由同一个有限原语言赋值表示。
    选择图只由原生成员模型的统一化模式产生。 -/
theoremₛ sc_uniform_of_schema_l (wf : WellFounded M.mem) {ω c X R D} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (dX : M.mem D X)
    (un : Sc_uniform_schema_d (smdl_structure_l I (R := R) src.1.2.1) ⟨D,dX⟩) : Sc_uniform_d I ω X R D := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  apply (sc_uniform_mem_l I Z.1 tr src dX).mpr
  intro E F n r i j f A space program hr hi hj _ hf hA sub total
  obtain_dep ⟨m,ψ,ρ,test⟩ := sbin_schema_l Z wf hw src.1 (rf_ext_mem_l I Z.1 tr src) space program hr hi hj hf
  let A₀ : L.Domain := ⟨A,hA⟩
  let D₀ : L.Domain := ⟨D,dX⟩
  have sub₀ : L.MemberSubset A₀ D₀ := fun x hx => (mem x D₀).mpr (sub x.val ((mem x A₀).mp hx))
  have total₀ x (hx : L.mem x A₀) : ∃ y, ψ.denote ρ x y := by
    obtain_dep ⟨y,hy,ty⟩ := total x.val ((mem x A₀).mp hx)
    exact ⟨⟨y,hy⟩,(test x ⟨y,hy⟩).mp ty⟩
  obtain_dep ⟨B,C,sel,select⟩ := un ψ ρ A₀ sub₀ total₀
  have f₀ := (smem_fn0_l I Z.1 src tr A₀ C B).mp sel
  refine_pack ⟨B.val,C.val,B.property,C.property,f₀,fun x y xy => ?_⟩
  let x₀ : L.Domain := ⟨x,tr A hA x (f₀.bound_l xy).1⟩
  let y₀ : L.Domain := ⟨y,tr C.val C.property y (f₀.bound_l xy).2⟩
  let η : Env L 3 := ⟨fun k => [x₀,y₀,B].get k,fun _ => B⟩
  let ζ := image_env_l (M := L) (N := M) Subtype.val η
  have h := (rd_entry0_sat_l ext η (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I src tr (rd_entry0_delta_l ..) η).mpr
      ((rd_entry0_sat_l Z.1 ζ (.bound 0) (.bound 1) (.bound 2)).mpr xy))
  exact (test x₀ y₀).mpr (select x₀ y₀ h)

/-- 先编译有界公式，再用小定义域上的统一化得到共同值域。
    值域只在选取函数以后出现，无需预先给各见证一个源内的界。 -/
theoremₛ Sc_uniform_d.delta_l {ω c X R D A} (hw : M.IsOmega ω) (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) (dx : M.mem D X) (sel : Sc_uniform_d I ω X R D)
    (ax : M.mem A X) (sub : M.MemberSubset A D) {m} (φ : Delta0BinarySchema m)
    (ρ : Env M m) (par : ∀ i, M.mem (ρ.bound i) X)
    (total : ∀ x, M.mem x A → ∃ y, M.mem y X ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ f B, M.mem f X ∧ M.mem B X ∧ Fn0_d A B f ∧
      ∀ x y, Rd_entry_d x y f → φ.toBinarySchema.denote ρ x y := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let η : Env N m := ⟨fun i => ⟨ρ.bound i,par i⟩,fun _ => ⟨A,ax⟩⟩
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨F,n,r,i,j,g,prog,hr,hi,hj,ne,hg,read⟩ :=
    sbin_compile_l Z hw src.1 space φ.toBinarySchema η
  have test x y (xx : M.mem x X) (yx : M.mem y X) :
      Sbin_d I X R E F n r i j g x y ↔ φ.toBinarySchema.denote ρ x y := by
    apply (read ⟨x,xx⟩ ⟨y,yx⟩).trans
    apply (BinarySchema.denote_iff φ.toBinarySchema η ⟨x,xx⟩ ⟨y,yx⟩).trans
    apply (smem_delta_image_l I src tr φ.delta0 ((η.push ⟨x,xx⟩).push ⟨y,yx⟩)).trans
    apply Iff.trans _ (BinarySchema.denote_iff φ.toBinarySchema ρ x y).symm
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨f,B,fx,bx,fn,law⟩ := (sc_uniform_mem_l I Z.1 tr src dx).mp sel
    E F n r i j g A space prog hr hi hj ne hg ax sub fun x xa =>
      (total x xa).imp fun y h => ⟨h.1,(test x y (tr A ax x xa) h.1).mpr h.2⟩
  exact ⟨f,B,fx,bx,fn,fun x y xy =>
    (test x y (tr A ax x (fn.bound_l xy).1) (tr B bx y (fn.bound_l xy).2)).mp (law x y xy)⟩

end YesMetaZFC.SetTheory.Internal
