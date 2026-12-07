import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 实际集合根的全内部闭性向成员满外层保持 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  (hM : M.Models ZF) (hN : N.Models ZF)
local_alias "K" => ZF.modelsKP hM
local_alias "L" => ZF.modelsKP hN
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L
include inj full hM hN

/-- 全内部分离的见证沿成员满图保持，固定代数句由实际同构保持。 -/
theorem image_sc_theory_l {ω c X R : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (root : Smdl_d I c X R) (h : Sc_theory_d I ω X R) : Sc_theory_d J (e ω) (e X) (e R) := by
  refine ⟨image_sc_separation_l e inj full hM hN hw hw' root.2.1 h.separation,fun _ η => ?_⟩
  obtain_dep ⟨f,_,onto,_,rel⟩ := image_smdl_iso_l e inj full K L root
  obtain_dep ⟨a,ha⟩ := root.2.1
  let ρ : Env (smdl_structure_l I (R := R) root.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨a,ha⟩⟩
  have truth := (formula_image_l f onto rel sc_algebra_m ρ).mp (h.algebra root.2.1 ρ)
  exact (Formula.closed_env_l _ sc_algebra_closed_l (funext (fun k => Fin.elim0 k))).mp truth

/-- 目标的全部程序和赋值均纳入比较，统一选择的图仍属于原集合根的像。 -/
theorem image_sc_uniform_l {ω c X R D : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (root : Smem_d I c X R) (tr : M.TransitiveSet X) (hD : M.mem D X)
    (h : Sc_uniform_d I ω X R D) : Sc_uniform_d J (e ω) (e X) (e R) (e D) := by
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  apply (sc_uniform_mem_l J hN.1 (image_transitive_l e full tr) (image_smem_l e inj full K L root)
    (mem.mpr hD)).mpr
  intro T F n r i j g A space' program' hr' hi' hj' hij hg hA' sub total
  obtain_dep ⟨n,F,program,rfl,rfl⟩ := image_sfm_pull_l e inj full hM hN hw hw' program'
  obtain ⟨r,hr,rfl⟩ := (full n r).mp hr'
  obtain ⟨i,hi,rfl⟩ := (full ω i).mp hi'
  obtain ⟨j,hj,rfl⟩ := (full ω j).mp hj'
  obtain ⟨A,hA,rfl⟩ := (full X A).mp hA'
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace hM I ω X
  obtain_dep ⟨f,hf,truth⟩ := image_sc_binary_assignment_l (R := R) e inj full hM hN hw hw' root.1.2.1
    space space' program hr hi hj hg
  have sub₀ x (hx : M.mem x A) := mem.mp (sub (e x) (mem.mpr hx))
  have total₀ : Scollect_d I X R E F n r i j f A X := by
    intro x hx
    obtain_dep ⟨y,hy,rel⟩ := total (e x) (mem.mpr hx)
    obtain ⟨y,hy₀,rfl⟩ := (full X y).mp hy
    exact ⟨y,hy₀,(truth x y (tr A hA x hx) hy₀).mpr rel⟩
  obtain_dep ⟨B,C,hB,hC,fn,choose⟩ := (sc_uniform_mem_l I hM.1 tr root hD).mp h
    E F n r i j f A space program hr hi hj (fun eq => hij (congrArg e eq)) hf hA sub₀ total₀
  have ff := fn0_function_l K fn
  have fn' := fn0_of_function_l L (image_function_l (hEN := hN.1) (hPN := KP.exists_pair L) e inj full ff)
  refine_pack ⟨e B,e C,mem.mpr hB,mem.mpr hC,fn',fun x y edge => ?_⟩
  obtain_dep ⟨a,b,edge₀,rfl,rfl⟩ := (image_entries_l e full ff.1.1 x y).mp edge
  have bounds := fn.bound_l edge₀
  exact (truth a b (tr A hA a bounds.1) (tr C hC b bounds.2)).mp (choose a b edge₀)

end YesMetaZFC.SetTheory.Internal
