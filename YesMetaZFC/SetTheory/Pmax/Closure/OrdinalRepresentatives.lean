import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionOrder

/-! # 源内全部临界长序数值代表形成一个集合 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Cl_decode_square0_d / cl_decode_square0_m (κ C j A B) in M using (Extensional M) :=
  ⟪B ⊆ C ∧ ∀ t ∈ C, t ∈ B ↔ ∃ n ∈ κ, rd_entry0_sat_l(t,n,j) ∧ n ∈ A⟫

private theoremₛ cl_decode_square0_delta_l {n} (κ C j A B : Term n) :
    (cl_decode_square0_m κ C j A B).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))

/-- 把较小的集合编号到 κ 后，在源模型内解码其整个幂集。 -/
theoremₛ co_power_of_index_l (K : M.Models KP) {κ C j P}
    (index : M.IsSetInjectionFromTo (kp_pair_l K) j C κ) (power : M.IsPowerSetOf P κ) :
    ∃ W, M.IsPowerSetOf W C := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ cl_decode_square0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ cl_decode_square0_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [κ,C,j].get i,fun _ => κ⟩
  have read A B : φ.toBinarySchema.denote ρ A B ↔ Cl_decode_square0_d κ C j A B := readₛ cl_decode_square0_sat_l K.1 ..
  obtain ⟨W,box⟩ := KP.collection_exists_d K φ ρ P (by
    intro A _
    obtainₛ B, cut := ⟪t ∈ C | ∃ n ∈ κ, rd_entry0_sat_l(t, n, j) ∧ n ∈ A⟫ via₀ K
    exact ⟨B,(read A B).mpr ⟨fun t tb => ((cut t).mp tb).1,fun t tc =>
      (cut t).trans (and_iff_right tc)⟩⟩)
  have covers f (sub : M.MemberSubset f C) : M.mem f W := by
    obtainₛ A, readA := ⟪n ∈ κ | ∃ t ∈ f, rd_entry0_sat_l(t, n, j)⟫ via₀ K
    obtain_dep ⟨B,bW,code⟩ := box A ((power A).mpr fun n hn => ((readA n).mp hn).1)
    have dec := (read A B).mp code
    have same : B = f := K.1.eq_of_same_members B f fun t => by
      constructor
      · intro tb
        obtain_dep ⟨n,_,tn,nA⟩ := (dec.2 t (dec.1 t tb)).mp tb
        obtain_dep ⟨u,uf,un⟩ := ((readA n).mp nA).2
        exact (index.2 t u n tn un).symm ▸ uf
      · intro tf
        obtain_dep ⟨n,nκ,tn⟩ := index.1.2.2 t (sub t tf)
        exact (dec.2 t (sub t tf)).mpr ⟨n,nκ,tn,(readA n).mpr ⟨nκ,t,tf,tn⟩⟩
    exact same ▸ bW
  obtainₛ V, hV := ⟪f ∈ W | f ⊆ C⟫ via₀ K
  exact ⟨V,fun f => (hV f).trans ⟨And.right,fun sub => ⟨covers f sub,sub⟩⟩⟩

/-- 从 κ 的幂集及方块编号构造所有源模型内部的 κ→κ 函数。 -/
theoremₛ cl_ordinal_function_space_l (K) ..
    (grid : M.IsCartesianProduct (kp_pair_l K) C κ κ)
    (index power) :
    ∃ F, ∀ f, M.mem f F ↔ Fn0_d κ κ f := by
  obtain_dep ⟨W,pow⟩ := co_power_of_index_l K index power
  obtainₛ F, hF := ⟪f ∈ W | Fn0_d(κ, κ, f)⟫ via₀ K
  refine ⟨F,fun f => (hF f).trans ⟨And.right,?_⟩⟩
  intro fn
  exact ⟨(pow f).mpr (fun t tf => (grid t).mpr (fn.1 t tf)),fn⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际 Pmax 条件的双幂集和内部 Hartogs 高度给出原生 κ^κ 集合。 -/
theoremₛ co_ordinal_function_space_l {ω Ω z q} (Q : Co_pmax_condition_d Z ω Ω z q)
    (hw : M.IsOmega ω) :
    ∃ F, M.mem F Q.D ∧ ∀ f, M.mem f F ↔ M.mem f Q.D ∧ Fn0_d Q.k.val Q.k.val f := by
  let L := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem (a b : L.Domain) := smem_member_l I Q.src.1 Q.src.2 a b
  let K := Q.kpD
  have wo : M.IsOmega (e Q.w) := Eq.mpr (congrArg M.IsOmega Q.omega_eq) hw
  obtain_dep ⟨C,j,grid,inj⟩ := co_ad_task_index_l Z K (Co_zf_core_d.separates_l Q.circle.core) e ei full
    Q.omega wo Q.height
  obtain_dep ⟨P,_,pow,_⟩ := Q.circle.double_power
  obtain_dep ⟨F,read⟩ := cl_ordinal_function_space_l K ((oc_grid_read_l K.1 (KP.exists_pair K)).mp grid) inj pow
  have readFn (f : L.Domain) : Fn0_d Q.k Q.k f ↔ Fn0_d Q.k.val Q.k.val f.val := by
    let ρ : Env L 2 := ⟨Fin.cases Q.k (fun _ => f),fun _ => f⟩
    exact (fn0_sat_l K.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((smem_delta_image_l I Q.src Q.transitive (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 ..))
  refine ⟨F.val,F.property,fun f => ⟨?_,?_⟩⟩
  · intro hf
    let a : L.Domain := ⟨f,Q.transitive F.val F.property f hf⟩
    exact ⟨a.property,(readFn a).mp ((read a).mp ((mem a F).mpr hf))⟩
  · rintro ⟨fD,fn⟩
    let a : L.Domain := ⟨f,fD⟩
    exact (mem a F).mp ((read a).mpr ((readFn a).mpr fn))

end YesMetaZFC.SetTheory.Pmax
