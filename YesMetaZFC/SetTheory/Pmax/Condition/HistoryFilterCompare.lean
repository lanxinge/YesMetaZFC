import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointCodingReal
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointAgreement
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionAlmostDisjoint
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorIdentityClass

section _merged_0_AlmostDisjointCodingTransport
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
    obtain_dep ⟨i₀,z₀,edge,rfl,rfl⟩ := image_entry_pull_l k l.1 e ei ef iz
    let ρ : Env L 3 := ⟨fun j => [ω,y,z₀].get j,fun _ => y⟩
    have read :
        Co_code_cofinal0_d ω y z₀ ↔ Co_code_cofinal0_d (e ω) (e y) (e z₀) :=
      (co_code_cofinal0_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        ((delta0_image_l e ei ef (co_code_cofinal0_delta_l ..) ρ).trans
          (co_code_cofinal0_sat_l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
    exact (image_member_l e ei ef).trans ((h.2 i₀ z₀ edge).trans read)

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
end _merged_0_AlmostDisjointCodingTransport

section _merged_1_HistoryFilterCompare
/-! # 共同起始行的后继滤子由共同末端图决定 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在同一真实源行上比较两条后继。已知后尾固定当前临界点时，
    从共同的原规范族末图逐个读取任意源子集，得到整份实际滤子相等。 -/
theorem co_history_filter_agree_l
    {ω c X R κ J P H₀ H₁ c₀ X₀ R₀ c₁ X₁ R₁ j₀ j₁ d₀ Y₀ S₀ d₁ Y₁ S₁ t₀ t₁ l₀ l₁ F : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (src : Co_row_d Z ω c X R κ J P)
    (wX : M.mem ω X) (sep : Sep_schema_d (smdl_structure_l I (R := R) src.model.1.2.1))
    (nw : (smdl_structure_l I (R := R) src.model.1.2.1).IsOmega ⟨ω,wX⟩)
    (height : (smdl_structure_l I (R := R) src.model.1.2.1).IsHartogsNumber (kp_pair_l src.kp)
      ⟨κ,src.kappa_mem⟩ ⟨ω,wX⟩)
    (ma : Co_ma_le_d (kp_pair_l src.kp) ⟨ω,wX⟩ ⟨κ,src.kappa_mem⟩)
    {a x G : (smdl_structure_l I (R := R) src.model.1.2.1).Domain}
    (aκ : (smdl_structure_l I (R := R) src.model.1.2.1).MemberSubset a ⟨κ,src.kappa_mem⟩)
    (xw : (smdl_structure_l I (R := R) src.model.1.2.1).MemberSubset x ⟨ω,wX⟩)
    (norm : Co_ad_norm_d (M := smdl_structure_l I (R := R) src.model.1.2.1) ⟨ω,wX⟩ ⟨κ,src.kappa_mem⟩ a x G)
    (s₀ : Smem_d I c₀ X₀ R₀) (tr₀ : M.TransitiveSet X₀)
    (s₁ : Smem_d I c₁ X₁ R₁) (tr₁ : M.TransitiveSet X₁)
    (suc₀ : Il_succ_d I ω c X R κ J H₀ c₀ X₀ R₀ j₀) (suc₁ : Il_succ_d I ω c X R κ J H₁ c₁ X₁ R₁ j₁)
    (end₀ : Smem_d I d₀ Y₀ S₀) (end₁ : Smem_d I d₁ Y₁ S₁) (te₀ : M.TransitiveSet Y₀) (te₁ : M.TransitiveSet Y₁)
    (tail₀ : Smap_d I ω c₀ d₀ X₀ Y₀ t₀) (tail₁ : Smap_d I ω c₁ d₁ X₁ Y₁ t₁)
    (fix₀ : Rd_entry_d κ κ t₀) (fix₁ : Rd_entry_d κ κ t₁)
    (comp₀ : It_comp_d j₀ t₀ l₀) (comp₁ : It_comp_d j₁ t₁ l₁)
    (g₀ : Rd_entry_d G.val F l₀) (g₁ : Rd_entry_d G.val F l₁) : H₀ = H₁ := by
  let L := smdl_structure_l I (R := R) src.model.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src.model src.transitive
  let w : L.Domain := ⟨ω,wX⟩
  let p : L.Domain := ⟨P,src.power_mem⟩
  let d : L.Domain := ⟨κ,src.kappa_mem⟩
  have mem (r s : L.Domain) := smem_member_l I src.model.1 src.model.2 r s
  have pow : L.IsPowerSetOf p d := by
    intro B
    constructor
    · intro h r rB
      exact (mem r d).mpr (((src.power B.val).mp ((mem B p).mp h)).2 r.val ((mem r B).mp rB))
    · intro sub
      apply (mem B p).mpr
      apply (src.power B.val).mpr
      refine ⟨B.property,fun r rB => ?_⟩
      obtain ⟨t,tB,rfl⟩ := (full B r).mp rB
      exact (mem t d).mp (sub t tB)
  have m₀ := (suc₀.arrow_l Z).2
  have m₁ := (suc₁.arrow_l Z).2
  obtain_dep ⟨e₀,map₀,c₀'⟩ := it_comp_elementary_l Z m₀ tail₀
  obtain_dep ⟨e₁,map₁,c₁'⟩ := it_comp_elementary_l Z m₁ tail₁
  have lmap₀ : Smap_d I ω c d₀ X Y₀ l₀ := It_comp_d.unique_l Z.1 c₀' comp₀ ▸ map₀
  have lmap₁ : Smap_d I ω c d₁ X Y₁ l₁ := It_comp_d.unique_l Z.1 c₁' comp₁ ▸ map₁
  obtain_dep ⟨_,_,shift₀,domain₀,read₀⟩ := il_succ_critical_read_l Z hw src.model s₀ src.transitive tr₀
    src.kappa_mem src.ideal_mem src.kp src.theory src.uniform wf src.limit src.bounded src.normal suc₀
  obtain_dep ⟨_,_,_,domain₁,read₁⟩ := il_succ_critical_read_l Z hw src.model s₁ src.transitive tr₁
    src.kappa_mem src.ideal_mem src.kp src.theory src.uniform wf src.limit src.bounded src.normal suc₁
  obtain_dep ⟨η,_,kη⟩ := lmap₀.1.1.2.2 κ src.kappa_mem
  obtain_dep ⟨μ,kμ,μη⟩ := (comp₀.2 κ η).mp kη
  have κη := (Smap_d.member_l I Z hw s₀ end₀ tail₀ fix₀ μη).mp (shift₀ μ kμ)
  have entry : ∃ z, Rd_entry_d κ z F := by
    obtain_dep ⟨_,_,_,_,Y,_,_,_,_,fn,_⟩ := norm
    obtain_dep ⟨Y',_,yy⟩ := lmap₀.1.1.2.2 Y.val Y.property
    have f := (smem_fn0_l I Z.1 src.model src.transitive d Y G).mp fn
    have f' := (Smap_d.function_l Z hw src.transitive te₀ src.model end₀ lmap₀ kη yy g₀).mp f
    exact (f'.2.1 κ κη).imp fun _ h => h.2
  obtain_dep ⟨z,kz⟩ := entry
  have agree B (bX : M.mem B X) (sub : M.MemberSubset B κ) : M.mem B H₀ ↔ M.mem B H₁ := by
    obtain_dep ⟨B₀,h₀,bb₀⟩ := m₀.1.1.2.2 B bX
    obtain_dep ⟨B₁,h₁,bb₁⟩ := m₁.1.1.2.2 B bX
    obtain_dep ⟨C₀,_,bC₀⟩ := tail₀.1.1.2.2 B₀ h₀
    obtain_dep ⟨C₁,_,bC₁⟩ := tail₁.1.1.2.2 B₁ h₁
    have bc₀ := (comp₀.2 B C₀).mpr ⟨B₀,bb₀,bC₀⟩
    have bc₁ := (comp₁.2 B C₁).mpr ⟨B₁,bb₁,bC₁⟩
    obtain_dep ⟨y,read⟩ := co_ad_native_code_l Z src.kp wf e ei full sep nw hw height pow ma aκ xw norm
      (B := (⟨B,bX⟩ : L.Domain))
    have r₀ := co_code_real_end_l Z hw src.model end₀ src.transitive te₀ lmap₀ src.kp wX bc₀ g₀ y read
    have r₁ := co_code_real_end_l Z hw src.model end₁ src.transitive te₁ lmap₁ src.kp wX bc₁ g₁ y read
    exact (read₀ B B₀ bX sub bb₀).trans ((Smap_d.member_l I Z hw s₀ end₀ tail₀ fix₀ bC₀).trans
      ((co_code_real_compare_l r₀ r₁ kz).trans ((Smap_d.member_l I Z hw s₁ end₁ tail₁ fix₁ bC₁).symm.trans
        (read₁ B B₁ bX sub bb₁).symm)))
  exact Z.1.eq_of_same_members H₀ H₁ fun B => ⟨fun bH => by
    obtain_dep ⟨x,s⟩ := domain₀ B bH
    exact (agree B x s).mp bH,
    fun bH => by
      obtain_dep ⟨x,s⟩ := domain₁ B bH
      exact (agree B x s).mpr bH⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HistoryFilterCompare
