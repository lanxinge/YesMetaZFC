import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverReduction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreLocalSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNesting
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWindow

/-! # 从同一个短鼠池生成部分坍塌的每个元素

先在 K 的后继基数上凝聚，再把各前段收集到由整个池生成的相对构造类。
固定一条反射公式即可在同一个逆坍塌中读回所有相对层见证。
不能由逐点读回断言 E 本身属于相对构造类。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F T x : M.Domain}
  {Φ : List Lr_formula}

noncomputable def dj_basis_seed_formula : Lr_formula :=
  ⟨2, dj_mouse_construct_m .newest (.bound 1), by simp -implicitDefEqProofs⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_hered_d.pool_l {d t : D.Domain}
    (ct : D.IsCardinal J t) (cd : D.IsCardinal J d)
    (wd : M.mem ω d.val) (dt : D.mem d t)
    (basis : Dj_basis_d k ω t.val P) (hx : Dj_hered_d k ω t.val x) :
    Dj_built_d k ω t.val P x := by
  obtain_dep ⟨T,i,it,tr,xt,sm⟩ := hx
  let a : D.Domain := ⟨i,t.property.transitive_l Z it⟩
  obtainₛ o,ho := ⟪ωₛ[D]⟫ via W
  have im := dj_core_inner_l Z ω
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have od : D.mem o d := Eq.mpr (congrArg (fun z => M.mem z d.val) eq) wd
  obtain_dep ⟨v,vt,inf,av,dv⟩ := ZF.common_cardinal_l J W ct.1
    (ct.1.transitive d dt o od) (show D.mem a t from it) dt
  obtain_dep ⟨q,nq⟩ := ZF.exists_hartogsNumber W J v
  have iq := (nq.2 a (ct.1.mem it)).mpr av
  have qt : D.MemberSubset q t := by
    rcases KP.ordinal_trichotomy_l l nq.1 ct.1 with e | lt | gt
    · exact e ▸ fun _ m => m
    · exact ct.1.transitive q lt
    · exact (ZF.cardinal_not_le_member_l J W ct vt ((nq.2 t ct.1).mp gt)).elim
  have wv : M.mem ω v.val := by
    rcases KP.ordinal_trichotomy_l l cd.1 inf.1.1 with e | lt | gt
    · exact e ▸ wd
    · exact Eq.mp (congrArg (fun z => M.mem z v.val) eq) (inf.1.1.transitive d lt o od)
    · exact (ZF.cardinal_not_le_member_l J W cd gt dv).elim
  have xq : Dj_hered_d k ω q.val x := ⟨T,i,iq,tr,xt,sm⟩
  obtain_dep ⟨r,G,L,b,Y,rq,lim,_,front,tc,bq,ly,xy,_,_⟩ := xq.condense_l C hw wv inf.1 nq
  have raw := KP.kp_sub_image_l Subtype.val im.full qt
  have ot := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ct.1
  exact ⟨r,raw r rq,b,raw b bq,G,L,Y,front,fun s hs =>
    (basis s).mpr ((front s hs).1.mono_l (ot.transitive r (raw r rq))),tc,ly,xy⟩

theoremₛ Dj_hered_d.basis_l {d t : D.Domain}
    (ct : D.IsCardinal J t) (cd : D.IsCardinal J d)
    (wd : M.mem ω d.val) (dt : D.mem d t)
    (basis : Dj_basis_d k ω t.val P) (hx : Dj_hered_d k ω t.val x) :
    Dj_mouse_construct_d P x := by
  have im := dj_core_inner_l Z ω
  have ot := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ct.1
  obtain_dep ⟨r,rt,b,bt,G,L,Y,front,sub,tc,ly,xy⟩ := hx.pool_l C hw ct cd wd dt basis
  have seed := dj_mouse_construct_self_l Z P
  have base := front.collect_l C hw (ot.mem rt) (B := P) fun s hs =>
    seed.transitive_l Z (sub s hs)
  exact base.mono_l Z ⟨L,tc,b,Y,⟨ot.mem bt,ly⟩,xy⟩

theoremₛ Dj_front_d.missing_seed_l {s}
    (oe : M.IsOrdinal η) (front : Dj_front_d k ω η S)
    (short : Dj_short_d k ω η s) (miss : ¬ M.mem s S) : Dj_mouse_construct_d s S := by
  refine front.collect_l C hw oe ?_
  intro t ts
  obtain ⟨m,prior⟩ := front t ts
  rcases dj_mouse_compare_l C hw m.mouse_l short.mouse_l with e | lt | gt
  · exact (miss (e ▸ ts)).elim
  · exact lt.construct_l Z hw
  · exact (miss (prior s short gt)).elim

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include inf hd bad g

theoremₛ Dj_reduction_d.seed_l
    (read : dj_basis_seed_formula ∈ Φ) (xe : M.mem x E) :
    ∃ R i Y, Tc_d S R ∧ M.mem i δ ∧ Relative.Ja_value_d R i Y ∧ M.mem x Y ∧
      M.mem R B ∧ M.mem i B ∧ M.mem Y B := by
  have m := g.toLr_map_d
  have xb := m.trans E (m.src_l g.part) x xe
  obtain_dep ⟨y,xy⟩ := m.value_l xb
  let t : D.Domain := ⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have im := dj_core_inner_l Z ω
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have ct : D.IsCardinal J t := bad.cardinal_l Z hw inf.1.1
  have dt : D.mem d t := bad.successor_below_l (M := M) C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have hy := (g.targetPart y).mp ((m.mem_l Z hw xy g.part).mp xe)
  have target := hy.basis_l C hw ct cd wd dt g.basis
  let N := rt_model_l B m.ne_l
  let p := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨S,m.src_l g.pool⟩
  let u : N.Domain := ⟨x,xb⟩
  let ρ : Env N 2 := ⟨Fin.cases a (fun _ => u),fun _ => a⟩
  let ξ : Env M 2 := ⟨Fin.cases P (fun _ => y),fun _ => P⟩
  have reflect := m.sat_l Z hw read ρ ξ (Fin.cases g.pool (fun _ => xy))
  have c : Dj_mouse_construct_d a u := (dj_mouse_construct_sat_l p ρ .newest (.bound 1)).mp
    (reflect.mpr ((dj_mouse_construct_sat_l k ξ .newest (.bound 1)).mpr target))
  obtain_dep ⟨R,i,Y,tr,oi,ly,xY,rb,ib,yb⟩ := rt_dj_construct_l Z m (a := a) (u := u) c
  obtainₛ _, inc := ⟪i ↪ B⟫ using I via (m.trans i ib)
  obtain_dep ⟨_,num⟩ := g.size
  exact ⟨R,i,Y,tr,(hd.2 i oi).mpr (ZF.exists_compositionInjection Z I inc num),ly,xY,rb,ib,yb⟩

theoremₛ Dj_reduction_d.missing_seed_l {s}
    (read : dj_basis_seed_formula ∈ Φ)
    (short : Dj_short_d k ω η s) (miss : ¬ M.mem s S) (xe : M.mem x E) :
    Dj_mouse_construct_d s x := by
  have seed := g.span.front.missing_seed_l C hw g.height short miss
  obtain_dep ⟨R,i,Y,tr,id',ly,xY,_⟩ := g.seed_l C hw inf hd bad read xe
  exact seed.mono_l Z ⟨R,tr,i,Y,⟨hd.1.mem id',ly⟩,xY⟩

end YesMetaZFC.SetTheory.InnerModel
