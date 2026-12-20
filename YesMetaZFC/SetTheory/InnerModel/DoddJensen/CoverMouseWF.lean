import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseSync
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseReplay

/-! # 首只短鼠在任意高迭代上的良基性

首个遗漏与指定的初始移动在两壳中对齐。其后的长度无须对齐。
真下降列压下去得到一份早期见证，预留时另选的一份见证由同长复制排除。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η τ S T s n ν B p d X U Y L r D E : M.Domain} {Ψ : List Lr_formula}

variable (l : M.Models KP) in
private set_predicate Dj_later_d / dj_later_m (s n d X U Y) in M using l :=
  ⟪Dj_mouse_at_d(s,n,d,X,U) ∧ ∃ i b V, Dj_iterate_d(d,X,U,i,b,Y,V)⟫

local_alias "dj_later_f" =>
  (⟨6,dj_later_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5),
    by simp -implicitDefEqProofs⟩ : Lr_formula)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

private theoremₛ Dj_mouse_sync_m.later_l {F : List M.Domain} {e P R H}
    (hw : M.IsOmega ω) (q : Dj_mouse_sync_m k ω η τ S T s n ν B p [dj_later_f] F)
    (ed : Rd_entry_d e d q.σ) (px : Rd_entry_d P X q.σ) (ru : Rd_entry_d R U q.σ)
    (hy : Rd_entry_d H Y q.σ) (run : Dj_later_d k s n d X U Y) : Dj_later_d k q.t q.l e P R H := by
  have m := q.map
  let N := rt_model_l q.A m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let t : N.Domain := ⟨q.t,m.src_l q.seed⟩
  let a : N.Domain := ⟨q.l,m.src_l q.step⟩
  let b : N.Domain := ⟨e,m.src_l ed⟩
  let x : N.Domain := ⟨P,m.src_l px⟩
  let u : N.Domain := ⟨R,m.src_l ru⟩
  let y : N.Domain := ⟨H,m.src_l hy⟩
  let ρ : Env N 6 := ⟨fun i => [t,a,b,x,u,y].get i,fun _ => t⟩
  let ξ : Env M 6 := ⟨fun i => [s,n,d,X,U,Y].get i,fun _ => s⟩
  have par : ∀ i, Rd_entry_d (ρ.bound i).val (ξ.bound i) q.σ :=
    Fin.cases q.seed (Fin.cases q.step (Fin.cases ed (Fin.cases px (Fin.cases ru (Fin.cases hy fun i => i.elim0)))))
  have eq := m.sat_l Z hw (show dj_later_f ∈ [dj_later_f] from List.mem_singleton.mpr rfl) ρ ξ par
  have back : Dj_later_d l t a b x u y :=
    (dj_later_sat_l l l.1 ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      (eq.mpr ((dj_later_sat_l k k.1 ξ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr run))
  obtain_dep ⟨⟨v,w,z,code,move⟩,i,c,V,last⟩ := back
  let f : N.Domain → M.Domain := Subtype.val
  have fi : Function.Injective f := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l m.trans m.ne_l
  exact ⟨⟨v.val,w.val,z.val,rt_triple_image_l m.trans m.ne_l code,move.image_l l k f fi full⟩,
    i.val,c.val,V.val,last.image_l l k f fi full⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 对任意初始移动 n，只要临界点已越过 η，所有后续层中的实际函数图
都可用作代表。只需在 B 与迭代层共有的低表上调用 p。 -/
theoremₛ Dj_prepared_d.mouse_wf_l {i b V} (hw : M.IsOmega ω) (wm : M.mem ω μ)
    (reg : M.IsRegularCardinal I μ) (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
    (lim : M.IsLimitOrdinal η) (front : Dj_front_d k ω η S) (first : Dj_first_d k ω η S s)
    (et : Rd_entry_d η τ p) (st : Rd_entry_d S T p) (nv : Rd_entry_d n ν p)
    (move : Dj_mouse_at_d k s n d X U) (high : M.MemberSubset η d)
    (next : Dj_iterate_d k d X U i b Y V) (dom : Dj_table_domain_d η B Y L)
    (cut : M.IsRestrictionOf I r p L) (raw : Dj_gap_raw_d η Y Y r D E) : Wf_rel_d D E := by
  apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
  intro w fn desc
  obtain_dep ⟨O,points,_⟩ := raw.points_l Z hw fn
  have bad := dj_gap_bad_iff_l.mpr ⟨D,E,raw,fn,desc,points⟩
  obtain_dep ⟨_,_,_,N,_,tn,_,_,map,_⟩ := top.graph
  have lb : M.MemberSubset L B := fun x xl => ((dom.read_l x).mp xl).2.1
  obtain_dep ⟨G,rows⟩ := bad.rows_l k tn (cut.isSetFunctionFromTo map.1.1 lb)
  let F := [d,X,U,Y,L,N,r,G,w]
  obtain ⟨q⟩ := prep.mouse_sync_l C hw wm reg top lim front first et st nv [dj_later_f] F
  obtain_dep ⟨e,ed⟩ := q.hit d (by simp [F])
  obtain_dep ⟨P,px⟩ := q.hit X (by simp [F])
  obtain_dep ⟨R,ru⟩ := q.hit U (by simp [F])
  obtain_dep ⟨H,hy⟩ := q.hit Y (by simp [F])
  obtain_dep ⟨J,jl⟩ := q.hit L (by simp [F])
  obtain_dep ⟨N₀,nn⟩ := q.hit N (by simp [F])
  obtain_dep ⟨r₀,rr⟩ := q.hit r (by simp [F])
  obtain_dep ⟨G₀,gg⟩ := q.hit G (by simp [F])
  obtain_dep ⟨w₀,ww⟩ := q.hit w (by simp [F])
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := q.map.delta_l Z hw φ c d
  have below : M.MemberSubset q.θ e := by
    transferₛ from high via delta using [q.height,ed] reading Formula.satisfies_subset_iff
  have low : Dj_table_domain_d q.θ q.u H J := by
    transferₛ from dom via delta using [q.height,q.hull,hy,jl,dj_table_domain_delta_l]
  obtain_dep ⟨base,_,_,_,run⟩ := q.later_l Z hw ed px ru hy ⟨move,i,b,V,next⟩
  obtainₛ f,res := ⟪q.j ↾ J⟫ using I
  obtain_dep ⟨D₀,E₀,small⟩ := dj_gap_raw_l Z q.θ H H f
  have ⟨it,sub⟩ := move.stage_l Z first.1.mouse_l
  have wf := q.reserve.well_founded_l C hw q.map top q.inverse.2.1 q.reach q.commute
    q.index q.pool q.pos q.first base below ed px ru it sub run low res small
  obtain_dep ⟨_,_,lh⟩ := run.stage_l.level
  have tj := low.trans_l ((q.map.limit_l Z hw q.height).mpr lim).1 q.inverse.1
    (ja_value_trans_l (ZF.models_kpi_l Z) lh)
  exact rows.pull_l Z hw q.map map.1.1 q.inverse.2.1.1 cut res q.commute
    (fun x xj => ((low.read_l x).mp xj).2.1) tj q.height jl hy nn rr gg ww small wf

end YesMetaZFC.SetTheory.InnerModel
