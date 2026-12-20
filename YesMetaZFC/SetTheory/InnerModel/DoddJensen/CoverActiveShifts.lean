import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveSupport

/-! # 将普通迭代的有限支撑系统送到活动商

每张大层移位按代表图诱导唯一商移位。旧临界点列和常值嵌入同时固定的
club 上，商移位按真实序数坐标移动种子。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η B j θ T V a W Y P F d X U : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d F h)
  (gap : Dj_active_gap_d η B θ T V a W Y) (ed : M.MemberSubset η d)
  (sub : M.MemberSubset U X) (run : Dj_iterate_d k d X U θ θ T V)
include r gap ed sub run

theoremₛ Dj_regular_lift_d.shifts_l (tt : Rd_entry_d θ θ h.target.g) :
    ∃ H S, Fs_layer_d k ω θ h.target.U H S := by
  obtain_dep ⟨e,H,S,leg,sys,act⟩ := run.shift_l Z h.omega r.uncountable r.regular sub
  have fix := (leg.base_l Z sub).2.2.2
  have move {i l f g} (sh : Ot_shift_d I θ i l f) (fg : Rd_entry_d f g H) :
      Dj_base_d k θ T V θ T V g ∧ ∀ z, M.mem z η → Rd_entry_d z z g :=
    ⟨(act sh fg).1,fun z ze => (act sh fg).2 z z (fix _ (ed z ze))⟩
  obtain_dep ⟨D,code⟩ := h.support_l Z sys.toFs_system_d
  -- 所有移位图及其在商上的作用由背景函数空间一次界定。
  let t := h.target
  let Q := t.U
  let J := t.F
  let A := t.B
  let Ξ := h.Ξ
  obtainₛ G,src := ⟪θ ⟶ θ⟫ using I
  obtainₛ M',into := ⟪Q ⟶ Q⟫ using I
  obtainₛ C,join := ⟪G ∪ M'⟫
  obtainₛ E,_rel,read := ⟪f,b ∈ C | ∃ g, rd_entry0_sat_l(f,g,H) ∧ Dj_shift_quot_d(η,W,Ξ,j,J,A,Q,g,b)⟫ using I
  have unpack {f b} (fb : Rd_entry_d f b E) : ∃ g, Rd_entry_d f g H ∧
      Dj_shift_quot_d η W h.Ξ j t.F t.B t.U g b := ((read f b).mp fb).2.2
  have system : Fs_system_d k ω θ t.U E D := by
    refine ⟨code.total_l Z h gap sys.toFs_system_d,fun _ _ => code.finite_l Z h sys.toFs_system_d,?_,?_⟩
    · intro i l f sh
      obtain_dep ⟨g,fg⟩ := sys.realize sh
      obtain ⟨m,low⟩ := move sh fg
      obtain_dep ⟨b,q⟩ := (h.shift_l Z gap m low).quotient_l Z t
      exact ⟨b,(read f b).mpr ⟨(join f).mpr (.inl ((src f).mpr (sh.map_l I))),
        (join b).mpr (.inr ((into b).mpr (fn0_function_l k q.1))),g,fg,q⟩⟩
    · intro i l f b sh fb
      obtain_dep ⟨g,fg,q⟩ := unpack fb
      obtain ⟨m,low⟩ := move sh fg
      exact code.action_l Z h gap m low (sys.action sh fg) q
  obtain_dep ⟨B₀,cb,seed⟩ := sys.seeds
  obtain_dep ⟨B₁,cc,fixed⟩ := r.fixed
  obtain_dep ⟨B₂,cd,both⟩ := oc_inter_club_l I Z h.omega r.uncountable r.regular cb cc
  obtain_dep ⟨_,ou,lu⟩ := h.lift.level
  refine ⟨E,D,system,t.iso.transitive,?_,t.map.inject.1.output_mem_of_pairMember tt,?_,B₂,cd,?_⟩
  · intro x y z xu yu pair
    exact (ja_value_closed_l K ou lu).1 .opair x y x xu yu xu z (rd_opair_value_l Z.1 pair)
  · intro i l f b sh fb φ hd hc
    obtain_dep ⟨g,fg,q⟩ := unpack fb
    obtain ⟨m,low⟩ := move sh fg
    exact (h.shift_l Z gap m low).delta_l Z t q hd hc
  · intro i l f b sh fb x y xe ye xy
    obtain_dep ⟨g,fg,q⟩ := unpack fb
    obtain ⟨m,low⟩ := move sh fg
    obtain ⟨x₀,x₁⟩ := (both x).mp xe
    obtain ⟨y₀,y₁⟩ := (both y).mp ye
    exact (h.shift_l Z gap m low).constant_l Z t q (seed sh fg x₀ y₀ xy) (fixed _ x₁) (fixed _ y₁)

end YesMetaZFC.SetTheory.InnerModel
