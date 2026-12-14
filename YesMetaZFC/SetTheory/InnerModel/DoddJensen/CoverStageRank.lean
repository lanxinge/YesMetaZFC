import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePool
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute

/-! # 部分坍塌 E 的真实秩界

逆坍塌把 E 送到 K 的 Hτ。一次反射传递集上的对象秩表，
不用假设源壳计算的各个幂集与背景相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F T : M.Domain}
  {Φ : List Lr_formula}

variable (k : M.Models KP) in
set_predicate Dj_has_rank_d / dj_has_rank_m (T) in M using k :=
  ⟪∃ D f, Rk_table_d(T,D,f)⟫

noncomputable def dj_rank_test : Lr_formula :=
  ⟨1,dj_has_rank_m .newest,by simp -implicitDefEqProofs⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g

theoremₛ Dj_reduction_d.part_rank_l {V}
    (read : dj_rank_test ∈ Φ) (rank : V_d I η V) : M.MemberSubset E V := by
  have m := g.toLr_map_d
  let J := rt_model_l B m.ne_l
  let p := (KPi.models_iff_l.mp m.native).1
  let a : J.Domain := ⟨E,m.src_l g.part⟩
  let ρ : Env J 1 := ⟨fun _ => a,fun _ => a⟩
  let σ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have eq := m.sat_l Z hw read ρ σ (fun _ => g.part)
  have inner : Dj_has_rank_d a :=
    (dj_has_rank_sat_l p ρ .newest).mp
      (eq.mpr ((dj_has_rank_sat_l k σ .newest).mpr (rk_table_exists_l Z g.targetTrans)))
  obtain_dep ⟨D,f,h⟩ := inner
  obtain_dep ⟨D',dd⟩ := m.value_l D.property
  obtain_dep ⟨f',ff⟩ := m.value_l f.property
  let φ := rk_table_m (.newest : Term 3) (.bound 1) (.bound 2)
  let e : Env J 3 := ⟨Fin.cases a (Fin.cases D (fun _ => f)),fun _ => a⟩
  have transfer := delta0_image_l Subtype.val (fun _ _ he => Subtype.ext he)
    (rt_model_full_l m.trans m.ne_l) (φ := φ) (rk_table_delta_l ..) e
  have src : Rk_table_d E D.val f.val :=
    (rk_table_sat_l k (image_env_l (M := J) (N := M) Subtype.val e) .newest (.bound 1) (.bound 2)).mp
      (transfer.mp ((rk_table_sat_l p e .newest (.bound 1) (.bound 2)).mpr h))
  let env (v d u : M.Domain) : Env M 3 := ⟨Fin.cases v (Fin.cases d (fun _ => u)),fun _ => v⟩
  have eq' := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (rk_table_delta_l ..)
    (env E D.val f.val) (env F D' f') (Fin.cases g.part (Fin.cases dd (fun _ => ff)))
  have target : Rk_table_d F D' f' := (rk_table_sat_l k (env F D' f') .newest (.bound 1) (.bound 2)).mp
    (eq'.mp ((rk_table_sat_l k (env E D.val f.val) .newest (.bound 1) (.bound 2)).mpr src))
  obtain_dep ⟨_,_,_,rank',_⟩ := g.slice
  intro x xe
  obtain_dep ⟨r,rd,xr⟩ := src.2.2.1.2.1 x xe
  obtain_dep ⟨s,rs⟩ := m.value_l (m.trans D.val D.property r rd)
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans E (m.src_l g.part) x xe)
  have yf := ((g.targetPart y).mp ((m.mem_l Z hw xy g.part).mp xe)).rank_l Z hw
    (bad.cardinal_l Z hw inf.1.1) rank'
  exact (src.rank_mem_l Z xr rank).mpr ((m.mem_l Z hw rs g.image).mpr
    ((target.rank_mem_l Z ((m.entry_l Z hw xy rs ff).mp xr) rank').mp yf))

end YesMetaZFC.SetTheory.InnerModel
