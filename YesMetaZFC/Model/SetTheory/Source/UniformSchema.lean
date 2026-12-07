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
theorem sc_uniform_of_schema_l (wf : WellFounded M.mem) {ω c X R D : M.Domain} (hw : M.IsOmega ω)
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

end YesMetaZFC.SetTheory.Internal
