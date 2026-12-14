import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageGraph
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseLocal

/-! # 在同一逆坍塌中同步两条正规迭代

只把目标鼠模型的 τ 次迭代载体加入预留集合。由同一张图，源中实有
η 次迭代。后者的临界点不低于 η；故在 δ 次迭代中出现的所有
η 以下有界码，甚至已属于源的遗传片段。这里不说两种嵌入相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F X V Y W' T : M.Domain}
  {Φ : List Lr_formula}

variable (p : M.Models KP) in
set_predicate Dj_destination_d / dj_destination_m (κ X U i Y) in M using p :=
  ⟪∃ a V, Dj_iterate_d(κ,X,U,i,a,Y,V)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
include hw

theoremₛ Dj_local_stage_d.destination_l (s : Dj_local_stage_d k ω δ Y V)
    (ot : M.IsOrdinal τ) :
    ∃ R, Dj_core_d k ω R ∧ Dj_destination_d k δ Y V τ R := by
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ (s.2.2.1.stage_l Z).ordinal⟩
  let y : D.Domain := ⟨Y,s.1⟩
  let v : D.Domain := ⟨V,s.2.1⟩
  let t : D.Domain := ⟨τ,dj_core_ordinal_l Z τ ot⟩
  have im := dj_core_inner_l Z ω
  have ord := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := t)).mpr ot
  have it := (dj_core_iterable_iff_l Z hw (d := d) (x := y) (u := v)).mpr s.2.2.1
  obtain_dep ⟨α,L,Q',G,K,T',suc,h⟩ := it.at_l ord
  obtain_dep ⟨a,R,H,c,f,at'⟩ := h.at_l suc.predecessor_mem
  have move := h.iterate_l W at'
  exact ⟨R.val,R.property,a.val,H.val,move.image_l l k Subtype.val im.inj im.full⟩

theoremₛ Dj_lift_d.destination_l {N R}
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (read : (⟨5,dj_destination_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (xy : Rd_entry_d X Y j) (wv : Rd_entry_d W' V j) (nr : Rd_entry_d N R j)
    (it : Dj_iterable_d k κ X W') (dst : Dj_destination_d k δ Y V τ R) :
    ∃ a H, Dj_iterate_d k κ X W' η a N H ∧ M.MemberSubset η a := by
  have m := g.toLr_map_d
  let J := rt_model_l B m.ne_l
  let p := (KPi.models_iff_l.mp m.native).1
  let d : J.Domain := ⟨κ,m.src_l g.move⟩
  let x : J.Domain := ⟨X,m.src_l xy⟩
  let w : J.Domain := ⟨W',m.src_l wv⟩
  let i : J.Domain := ⟨η,m.src_l g.image⟩
  let z : J.Domain := ⟨N,m.src_l nr⟩
  let ρ : Env J 5 := ⟨Fin.cases d (Fin.cases x (Fin.cases w (Fin.cases i (fun _ => z)))),fun _ => d⟩
  let σ : Env M 5 := ⟨Fin.cases δ (Fin.cases Y (Fin.cases V (Fin.cases τ (fun _ => R)))),fun _ => δ⟩
  have eq := m.sat_l Z hw read ρ σ
    (Fin.cases g.move (Fin.cases xy (Fin.cases wv (Fin.cases g.image (fun _ => nr)))))
  have inner : Dj_destination_d p d x w i z :=
    (dj_destination_sat_l p ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      (eq.mpr ((dj_destination_sat_l k σ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr dst))
  obtain_dep ⟨a,H,r⟩ := inner
  have actual : Dj_iterate_d k κ X W' η a.val N H.val :=
    r.image_l p k Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l)
  refine ⟨a.val,H.val,actual,?_⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,h,u⟩ := actual
  exact ((dj_history0_iff_l k).mp h).index_bound_l Z it u.1

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
include hw inf hd bad g

/-- 低秩读回的遗传版本。条件只是码的像属于 K，未要求其本身有 K 编号。 -/
theoremₛ Dj_reduction_d.low_hered_l {b H x y}
    (be : M.mem b η) (sq : M.IsCartesianProduct I H b b)
    (loc : M.MemberSubset x b ∨ M.MemberSubset x H)
    (xy : Rd_entry_d x y j) (cy : Dj_core_d k ω y) : M.mem x E := by
  have m := g.toLr_map_d
  obtain_dep ⟨β,ab⟩ := m.value_l (m.trans η (m.src_l g.image) b be)
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  obtainₛ L, prod := ⟪β ×ₖ β⟫
  let φ := ra_bounded_m (.newest : Term 2) (.bound 1)
  let ρ (i x : M.Domain) : Env M 2 := ⟨Fin.cases i (fun _ => x),fun _ => x⟩
  have sat i x : Formula.satisfies (ρ i x) φ ↔ Ra_bounded_d i x := ra_bounded_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))
    (ρ b x) (ρ β y) (Fin.cases ab (fun _ => xy))
  have low := (ra_bounded_iff_l prod).mp ((sat β y).mp
    (eq.mp ((sat b x).mpr ((ra_bounded_iff_l sq).mpr loc))))
  have bt := (m.mem_l Z hw ab g.image).mp be
  let v : D.Domain := ⟨β,dj_core_ordinal_l Z β (lim.1.mem bt)⟩
  have wt := lim.1.transitive δ dt ω ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have ct := bad.cardinal_l Z hw inf.1.1
  exact (m.mem_l Z hw xy g.part).mpr ((g.targetPart y).mpr
    (dj_bounded_hered_l C hw (d := t) (v := v) wt ct bt prod cy low))

theoremₛ Dj_reduction_d.iterate_hered_l {d a N H R L J' b Q' x}
    (nr : Rd_entry_d N R j) (cr : Dj_core_d k ω R)
    (left : Dj_iterate_d k d X W' η a N H) (ea : M.MemberSubset η a)
    (right : Dj_iterate_d k d X W' δ δ L J')
    (be : M.mem b η) (sq : M.IsCartesianProduct I Q' b b)
    (loc : M.MemberSubset x b ∨ M.MemberSubset x Q') (xl : M.mem x L) :
    M.mem x E := by
  have st := left.stage_l
  obtain_dep ⟨G,rank⟩ := ZF.v_exists_l I Z st.ordinal
  have below u (ub : M.mem u b) := ZF.v_ordinal_mem_l I Z rank (st.ordinal.transitive b (ea b be) u ub)
  have small : M.MemberSubset x G := by
    intro z zx
    rcases loc with sub | sub
    · exact below z (sub z zx)
    obtain_dep ⟨u,ub,v,vb,uv⟩ := (sq z).mp (sub z zx)
    exact ZF.v_kpair_mem_l Z st.limit_l rank (below u ub) (below v vb) uv
  have xn := left.later_rank_l Z (g.toDj_lift_d.below_l Z hd) right rank small xl
  have m := g.toLr_map_d
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans N (m.src_l nr) x xn)
  exact g.low_hered_l C hw inf hd bad be sq loc xy (cr.transitive_l Z ((m.mem_l Z hw xy nr).mp xn))

end YesMetaZFC.SetTheory.InnerModel
