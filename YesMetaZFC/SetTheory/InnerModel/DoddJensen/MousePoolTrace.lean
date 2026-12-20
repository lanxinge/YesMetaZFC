import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MousePool

/-! # 在原像上按真实顺序切取有限反射所得的鼠模型族

同一标记在原像和背景中选出完全相同的初段。任意更早的相对构造层
因此都能在原像中重作，其像仍属于 K。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ U B j : M.Domain} {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "o" => (⟨ω, h.omega⟩ : N.Domain)
variable {b S : N.Domain} (basis : Dj_basis_d k ω θ U) (su : Rd_entry_d S.val U j)
  (lim : M.IsLimitOrdinal b.val) (pool : Dj_basis_layers_d l o b S)
include hw h basis su lim pool

theoremₛ Dj_basis_layers_d.order_l {t s : N.Domain} (ht : N.mem t S) (ss : N.mem s S) :
    Dj_mouse_lt_d l o t s ↔ Dj_mouse_lt_d k ω t.val s.val := by
  have front := pool.2.1.front_l Z hw h basis lim su
  have mouse s hs := (front s hs).1.mouse_l
  have up {x y : N.Domain} (xs : N.mem x S) (ys : N.mem y S) (lt : Dj_mouse_lt_d l o x y) :=
    lt.read_l C hw h (mouse _ xs) (mouse _ ys) (pool.hulls_l xs) (pool.hulls_l ys)
  refine ⟨up ht ss,fun lt => ?_⟩
  rcases pool.2.2.2.1 t ht s ss with rfl | hit | rev
  · exact (lt.asymm_l Z lt).elim
  · exact hit
  · exact (lt.asymm_l Z (up ss ht rev)).elim

theoremₛ Dj_basis_layers_d.cut_l {r t A : N.Domain} (ts : N.mem t S ∨ t = S)
    (cut : Dj_cut_d l o S r t A) : Dj_cut_d k ω S.val r.val t.val A.val := by
  have front := pool.2.1.front_l Z hw h basis lim su
  have mouse s hs := (front s hs).1.mouse_l
  have short (s : N.Domain) (ss : N.mem s S) :=
    pool.short_l Z h.trans h.ne_l l hw (r := r) ss (mouse s.val ss)
  have read (s : N.Domain) (ss : N.mem s S) :
      N.mem s A ↔ Dj_short_d k ω r.val s.val ∧
        (t.val = S.val ∨ ¬ (t.val = s.val ∨ Dj_mouse_lt_d k ω t.val s.val)) := by
    refine (cut s).trans ((and_iff_right ss).trans (and_congr (short s ss) ?_))
    rcases ts with ht | rfl
    · exact or_congr ⟨congrArg Subtype.val, fun e => Subtype.ext e⟩ (not_congr (or_congr ⟨congrArg Subtype.val, fun e => Subtype.ext e⟩ (pool.order_l C hw h basis su lim ht ss)))
    · exact iff_of_true (.inl rfl) (.inl rfl)
  intro x
  constructor
  · intro xa
    let s : N.Domain := ⟨x, h.trans A.val A.property x xa⟩
    have ss := ((cut s).mp xa).1
    exact ⟨ss, (read s ss).mp xa⟩
  · rintro ⟨xs, rest⟩
    exact (read ⟨x, h.trans S.val S.property x xs⟩ xs).mpr rest

omit basis su lim pool in
theoremₛ lr_core_image_l {V : N.Domain} {W : M.Domain}
    (core : (⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (vw : Rd_entry_d V.val W j) (cv : Dj_core_d l o V) : Dj_core_d k ω W := by
  let ρ : Env N 2 := ⟨Fin.cases o (fun _ => V), fun _ => o⟩
  let η : Env M 2 := ⟨Fin.cases ω (fun _ => W), fun _ => ω⟩
  have sat := h.sat_l Z hw core ρ η (Fin.cases (h.omega_l Z hw) (fun _ => vw))
  balance [Iff.mp, dj_core_sat_l, (sat.mp ((dj_core_sat_l l ρ .newest (.bound 1)).mpr cv))]

theoremₛ Dj_basis_layers_d.recover_l {r a A T Y}
    (hr : M.mem r b.val) (ha : M.mem a b.val) (front : Dj_front_d k ω r A) (sub : M.MemberSubset A S.val)
    (tc : Tc_d A T) (ly : Relative.Ja_value_d T a Y) :
    ∃ V : N.Domain, V.val = Y ∧ Dj_core_d l o V := by
  have fs := pool.2.1.front_l Z hw h basis lim su
  obtain_dep ⟨t, ts, cut⟩ := front.index_l C hw sub (fun s ss => (fs s ss).1.mouse_l)
  let i : N.Domain := ⟨r, h.trans b.val b.property r hr⟩
  let d : N.Domain := ⟨a, h.trans b.val b.property a ha⟩
  let p : N.Domain := ⟨t, ts.elim (h.trans _ S.property _) (fun e => e.symm ▸ S.property)⟩
  have ps : N.mem p S ∨ p = S := ts.imp id (fun e => Subtype.ext e)
  obtain_dep ⟨E, R, V, cut', tr, level, cv⟩ := pool.2.2.2.2 i hr d ha p ps
  have raw := pool.cut_l C hw h basis su lim ps cut'
  have ea : E.val = A := Z.1.eq_of_same_members _ _ fun s => (raw s).trans (cut s).symm
  have full := rt_model_full_l h.trans h.ne_l
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have ext := tr.image_l h.native K Subtype.val ei full
  have im := Relative.ja_value_image_l Subtype.val ei full level
  have sc : Tc_d A R.val := Eq.mp (congrArg (fun z => Tc_d z R.val) ea) ext
  have eq := tc_unique_l Z.1 sc tc
  have out : Relative.Ja_value_d T a V.val := Eq.mp (congrArg (fun z => Relative.Ja_value_d z a V.val) eq) im
  have vy := Relative.ja_value_unique_l T K out ly
  exact ⟨V,vy,cv⟩

theoremₛ Dj_basis_layers_d.front_image_l {r A : N.Domain} (rb : N.mem r b)
    (front : Dj_front_d l o r A) (sub : N.MemberSubset A S) :
    Dj_front_d k ω r.val A.val := by
  have fs := pool.2.1.front_l Z hw h basis lim su
  have test (x : N.Domain) (xs : N.mem x S) :=
    pool.short_l Z h.trans h.ne_l l hw (r := r) xs (fs x.val xs).1.mouse_l
  intro x xa
  let s : N.Domain := ⟨x,h.trans _ A.property x xa⟩
  obtain ⟨short,low⟩ := front s xa
  have ss := sub s xa
  refine ⟨(test s ss).mp short,fun y hy yx => ?_⟩
  have ys := (fs x ss).2 y (hy.mono_l (lim.1.transitive r.val rb)) yx
  let t : N.Domain := ⟨y,h.trans _ S.property y ys⟩
  exact low t ((test t ys).mpr hy) ((pool.order_l C hw h basis su lim (t := t) (s := s) ys ss).mpr yx)

end YesMetaZFC.SetTheory.InnerModel
