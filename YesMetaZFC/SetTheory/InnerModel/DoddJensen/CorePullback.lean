import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFront

/-! # 任意核心模型集合的逆坍塌

把有界生成参数的存在和完整性加入反射表即可同时处理所有像中的集合。
因此对指定的秩切片、幂集和结构表，取原像后仍得到 K 的成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω B j : M.Domain}

variable (k : M.Models KP) in
private set_predicate Dj_support_d / dj_support_m (ω x) in M using k :=
  ⟪∃ θ A, Formula.satisfies_isLimitOrdinal_iff(θ) ∧ Dj_basis_d(ω,θ,A) ∧ Dj_extract_d(ω,θ,A,x)⟫

def Dj_pull_d (k : M.Models KP) (ω j : M.Domain) : Prop :=
  ∀ x y, Rd_entry_d x y j → Dj_core_d k ω y → Dj_core_d k ω x

def Dj_pull_size_d (k : M.Models KP) (ω j : M.Domain) : Prop :=
  ∀ a b x y, Rd_entry_d a b j → Rd_entry_d x y j → Dj_small_d k ω b y → Dj_small_d k ω a x

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

private theorem dj_support_l {x : M.Domain} (h : Dj_core_d k ω x) : Dj_support_d k ω x := by
  obtain_dep ⟨θ, A, lim, _, basis, hx⟩ := h.support_l C hw
  exact ⟨θ, A, lim, basis, basis.extract_l Z hw lim.1 hx⟩

section
variable {Φ : List Lr_formula} (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
include h

private theorem dj_support_reflect_l {u : N.Domain} {x : M.Domain} (ux : Rd_entry_d u.val x j)
    (mem : (⟨2, dj_support_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (hx : Dj_core_d k ω x) : Dj_support_d l ⟨ω, h.omega⟩ u := by
  let w : N.Domain := ⟨ω, h.omega⟩
  let ρ : Env N 2 := ⟨Fin.cases w (fun _ => u), fun _ => w⟩
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => x), fun _ => ω⟩
  have eq := h.sat_l Z hw mem ρ η (Fin.cases (h.omega_l Z hw) (fun _ => ux))
  exact (dj_support_sat_l l ρ .newest (.bound 1)).mp (eq.mpr
    ((dj_support_sat_l k η .newest (.bound 1)).mpr (dj_support_l C hw hx)))

private theorem dj_basis_image_l {a r : N.Domain} {A θ : M.Domain}
    (aj : Rd_entry_d a.val A j) (rj : Rd_entry_d r.val θ j)
    (mem : (⟨3, dj_basis_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (basis : Dj_basis_d l ⟨ω, h.omega⟩ r a) : Dj_basis_d k ω θ A := by
  let w : N.Domain := ⟨ω, h.omega⟩
  let ρ : Env N 3 := ⟨Fin.cases w (Fin.cases r (fun _ => a)), fun _ => w⟩
  let η : Env M 3 := ⟨Fin.cases ω (Fin.cases θ (fun _ => A)), fun _ => ω⟩
  have eq := h.sat_l Z hw mem ρ η (Fin.cases (h.omega_l Z hw) (Fin.cases rj (fun _ => aj)))
  exact (dj_basis_sat_l k η .newest (.bound 1) (.bound 2)).mp (eq.mp
    ((dj_basis_sat_l l ρ .newest (.bound 1) (.bound 2)).mpr basis))

private theorem dj_pull_l
    (m : (⟨2, dj_support_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (n : (⟨3, dj_basis_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) :
    Dj_pull_d k ω j := by
  intro x y xy hy
  let u : N.Domain := ⟨x, h.src_l xy⟩
  obtain_dep ⟨r, a, lim, basis, ex⟩ := dj_support_reflect_l C hw h (u := u) xy m hy
  obtain_dep ⟨θ, rt⟩ := h.value_l r.property
  obtain_dep ⟨A, aj⟩ := h.value_l a.property
  have ext := dj_basis_image_l C hw h (r := r) (a := a) aj rt n basis
  have lr := (rt_limit_l h.trans h.ne_l k r).mp lim
  have ha := (ex.front_l Z hw h ext lr aj).core_l C hw lr.1
  obtain_dep ⟨T, α, Y, tc, oa, ly, xy', _⟩ := rt_dj_construct_l Z h (a := a) (u := u) ex.1
  obtain_dep ⟨b, S, slice, base⟩ := ha
  exact ⟨b, S, slice, Dj_mouse_construct_d.mono_l Z base ⟨T, tc, α, Y, ⟨oa, ly⟩, xy'⟩⟩

/-- 把 K 中单射的存在性反射到传递载体。对见证再用一次核心模型谓词的反射，
    只需把它的像认作 K 集合，即可经凝聚把见证本身拉回 K。 -/
private theorem dj_pull_size_l (pull : Dj_pull_d k ω j)
    (m : (⟨3, dj_core_small_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (n : (⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) :
    Dj_pull_size_d k ω j := by
  intro a b x y ab xy small
  let w : N.Domain := ⟨ω, h.omega⟩
  let u : N.Domain := ⟨a, h.src_l ab⟩
  let v : N.Domain := ⟨x, h.src_l xy⟩
  let ρ : Env N 3 := ⟨Fin.cases w (Fin.cases u (fun _ => v)), fun _ => w⟩
  let η : Env M 3 := ⟨Fin.cases ω (Fin.cases b (fun _ => y)), fun _ => ω⟩
  have eq := h.sat_l Z hw m ρ η (Fin.cases (h.omega_l Z hw) (Fin.cases ab (fun _ => xy)))
  have sm : Dj_small_d l w u v := (dj_core_small_sat_l l ρ .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_core_small_sat_l k η .newest (.bound 1) (.bound 2)).mpr small))
  obtain_dep ⟨_, f, fc, fi⟩ := sm
  obtain_dep ⟨g, fg⟩ := h.value_l f.property
  let ξ : Env N 2 := ⟨Fin.cases w (fun _ => f), fun _ => w⟩
  let ζ : Env M 2 := ⟨Fin.cases ω (fun _ => g), fun _ => ω⟩
  have rel := h.sat_l Z hw n ξ ζ (Fin.cases (h.omega_l Z hw) (fun _ => fg))
  have cg : Dj_core_d k ω g := (dj_core_sat_l k ζ .newest (.bound 1)).mp
    (rel.mp ((dj_core_sat_l l ξ .newest (.bound 1)).mpr fc))
  exact ⟨pull x y xy small.1, f.val, pull f.val g fg cg,
    KP.kp_injection_image_l l k Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l h.trans h.ne_l) fi⟩

end

theorem dj_pull_hull_l {μ A : M.Domain} (inf : M.IsInfiniteCardinal I ω μ)
    (Φ : List Lr_formula) (size : M.CardinalLessOrEqual I A μ)
    (sub : M.MemberSubset ω A) (wa : M.mem ω A) :
    ∃ B j, Lr_map_d k ω B j Φ ∧ Dj_pull_d k ω j ∧ Dj_pull_size_d k ω j ∧ Lr_trace_d k ω μ j ∧ M.CardinalLessOrEqual I B μ ∧
      ∀ y, M.mem y A → ∃ x, M.mem x B ∧ Rd_entry_d x y j := by
  let p : Lr_formula := ⟨2, dj_support_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
  let q : Lr_formula := ⟨3, dj_basis_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let r : Lr_formula := ⟨3, dj_core_small_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let s : Lr_formula := ⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
  obtain_dep ⟨X, g, h, small, trace, all⟩ := ZFC.lr_small_model_l C hw inf (p :: q :: r :: s :: Φ) size sub wa
  have pull := dj_pull_l C hw h (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h' := h.small_l (Ψ := r :: s :: Φ) (fun _ ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  exact ⟨X, g, h'.small_l (fun _ ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), pull,
    dj_pull_size_l C hw h' pull (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    trace, small, all⟩

end YesMetaZFC.SetTheory.InnerModel
