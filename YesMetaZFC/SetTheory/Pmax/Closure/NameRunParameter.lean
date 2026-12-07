import YesMetaZFC.SetTheory.Pmax.Closure.NameRunEndpoint

/-! # 名称下降链参数并在同一准备行内成集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

private set_predicate Cl_name_param_member_d / cl_name_param_member_m (κ C x) in M using (Extensional M) :=
  ⟪∃ i ∈ κ, ∃ p D J a, rd_entry0_sat_l(i,p,C) ∧ rt_tuple0_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ x ∈ a⟫

/-- 分离所取的参数并就是每个旧根普通末腿的参数像，且并集本身属于原准备行。 -/
theorem Co_prepared_q_d.name_run_parameter_l {ω Ω A z X p₀ u x E : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    {C : W[Q.src,Q.R].Domain} (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E) :
    ∃ b : W[Q.src,Q.R].Domain, ∀ y, M.mem y b.val ↔
      ∃ i p, Rd_entry_d i p C.val ∧ ∃ R : Co_pmax_condition_d Z ω Ω z p, M.mem y R.a.val := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have pull {F : W.Domain} {i p : M.Domain} (ip : Rd_entry_d i p (e F)) :=
    cl_image_entry_pull_l K k e ei full ip
  let φ : UnarySchema 2 := {
    code := closedₛ[cl_name_param_member_m_freeClosed _ _ _ rfl rfl rfl] cl_name_param_member_m (.bound 1) (.bound 2) .newest }
  let ρ : Env W 2 := ⟨Fin.cases Q.k (fun _ => C),fun _ => C⟩
  have sat x : φ.denote ρ x ↔ Cl_name_param_member_d Q.k C x :=
    readₛ cl_name_param_member_sat_l k.1 ..
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  obtain_dep ⟨b,bread⟩ := sep φ ρ Q.k
  obtain_dep ⟨q,tag⟩ := Q.code
  let Pq := Q.condition_l CM (p := q) tag
  have read x : W.mem x b ↔ W.mem x Q.k ∧ Cl_name_param_member_d Q.k C x :=
    (bread x).trans (and_congr_right fun _ => sat x)
  refine ⟨b,fun x => ⟨?_,?_⟩⟩
  · intro xb
    obtain ⟨x,xb',rfl⟩ := (full b x).mp xb
    obtain_dep ⟨i,_,p,D,J,a,ip,code,xa⟩ := ((read x).mp xb').2
    have ip' := (rd i p C).mp ip
    obtain ⟨R⟩ := view.roots i.val p.val ip'
    have tag := (cl_tuple_image_l K.1 k.1 e ei full).mp code
    have eq : a.val = R.a.val := congrFun (rt_tuple_inj_l tag R.code) 2
    have xa' : M.mem x.val a.val := mem.mpr xa
    exact ⟨i.val,p.val,ip',R,eq ▸ xa'⟩
  · rintro ⟨i,p,ip,R,xa⟩
    obtain_dep ⟨i,p,ip',rfl,rfl⟩ := pull ip
    have ds := Rt_tuple_d.members_l R.code Q.transitive p.property
    let D : W.Domain := ⟨R.D,ds 0⟩
    let J : W.Domain := ⟨R.J.val,ds 1⟩
    let a : W.Domain := ⟨R.a.val,ds 2⟩
    have cap := (cl_condition_height_l Z Pq).2.2.1
    have rk := Q.name_counted_height_l CM R (view.counted i.val p.val ip)
    have xκ := cap.transitive R.k.val rk x (cl_condition_parameter_subset_l Z R x xa)
    let y : W.Domain := ⟨x,Q.transitive _ Q.k.property _ xκ⟩
    have code : Rt_tuple_d (fun j : Fin 3 => [D,J,a].get j) p :=
      (cl_tuple_image_l K.1 k.1 e ei full).mpr R.code
    exact mem.mpr ((read y).mpr ⟨mem.mp xκ,i,mem.mp ((view.conditions.2 i.val).mpr ⟨p.val,ip⟩),p,D,J,a,ip',code,mem.mp xa⟩)

end YesMetaZFC.SetTheory.Pmax
