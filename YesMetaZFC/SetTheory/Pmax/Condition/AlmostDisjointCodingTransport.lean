import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingReal
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointAgreement

/-! # 同一 U2 编码沿实际迭代箭头的读值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

/-- 编码里的无界交是有界公式，传递包含保持整份原编码。 -/
theorem co_code_real_image_l (k : L.Models KP) (l : M.Models KP)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {ω B G y : L.Domain} (h : Co_code_real_d ω B G y) : Co_code_real_d (e ω) (e B) (e G) (e y) := by
  refine ⟨?_,?_⟩
  · intro m my
    obtain ⟨a,ay,rfl⟩ := (ef y m).mp my
    exact (image_member_l e ei ef).mpr (h.1 a ay)
  · intro i z iz
    obtain ⟨i₀,z₀,edge,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei ef iz
    let ρ : Env L 3 := ⟨fun j => [ω,y,z₀].get j,fun _ => y⟩
    have read :
        Co_code_cofinal0_d ω y z₀ ↔ Co_code_cofinal0_d (e ω) (e y) (e z₀) :=
      (co_code_cofinal0_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        ((delta0_image_l e ei ef (co_code_cofinal0_delta_l ..) ρ).trans
          (co_code_cofinal0_sat_l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
    exact (image_member_l e ei ef).trans ((h.2 i₀ z₀ edge).trans read)

variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实数自身被实际箭头固定。原编码公式把它与源集合和源规范族的同一份末图相连。 -/
theorem co_code_real_end_l {ω c d X Y R S j B G b g : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (map : Smap_d I ω c d X Y j)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (wX : M.mem ω X)
    (bb : Rd_entry_d B b j) (gg : Rd_entry_d G g j)
    (y : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (read : Co_code_real_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wX⟩ ⟨B,map.1.1.input_mem_of_pairMember bb⟩
      ⟨G,map.1.1.input_mem_of_pairMember gg⟩ y) :
    Co_code_real_d ω b g y.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  have yω : M.MemberSubset y.val ω := by
    intro a ay
    obtain ⟨a₀,aY,rfl⟩ := (smem_full_l I src trX y a).mp ay
    exact (smem_member_l I src.1 src.2 a₀ ⟨ω,wX⟩).mp (read.1 a₀ aY)
  have ww := map.omega_l I Z hw trX trY src dst wX
  have rr := ec_subset_omega_fixed_l Z hw trX trY src dst map wX y.property yω
  let ρ : Env L 4 :=
    ⟨fun i => [⟨ω,wX⟩,⟨B,map.1.1.input_mem_of_pairMember bb⟩,⟨G,map.1.1.input_mem_of_pairMember gg⟩,y].get i,
      fun _ => y⟩
  let η : Env N 4 :=
    ⟨fun i => [⟨ω,map.1.1.output_mem_of_pairMember ww⟩,⟨b,map.1.1.output_mem_of_pairMember bb⟩,
      ⟨g,map.1.1.output_mem_of_pairMember gg⟩,⟨y.val,map.1.1.output_mem_of_pairMember rr⟩].get i,
      fun _ => ⟨y.val,map.1.1.output_mem_of_pairMember rr⟩⟩
  let φ := co_code_real_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := co_code_real_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have move := smap_source_l I Z hw src.1 dst.1 map φ closed ρ η
    (Fin.cases ww (Fin.cases bb (Fin.cases gg (Fin.cases rr (fun i => Fin.elim0 i)))))
  let l := map.native_models_l Z hw src.1 dst.1 k
  have endRead := (co_code_real_sat_l (hE := l.1) η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    (move.mp ((co_code_real_sat_l (hE := k.1) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr read))
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  exact co_code_real_image_l l (ZF.modelsKP Z) e ei (smem_full_l I dst trY) endRead

/-- U3 的末端读值。对同一实数和同一末端规范族，两个实际集合像在任一有效指标上的取值相同。 -/
theorem co_code_real_compare_l {ω B C G y i z : M.Domain}
    (b : Co_code_real_d ω B G y) (c : Co_code_real_d ω C G y)
    (row : Rd_entry_d i z G) : M.mem i B ↔ M.mem i C :=
  (b.2 i z row).trans (c.2 i z row).symm

end YesMetaZFC.SetTheory.Pmax
