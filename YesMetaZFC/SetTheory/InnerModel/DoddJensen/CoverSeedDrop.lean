import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedMap

/-! # 第一次压缩 η 的相对 Jensen 后继层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {T η d L H : M.Domain}

variable (k : M.Models KP) in
private set_predicate Dj_seed_step_d / dj_seed_step_m (T η a) in M using k.1, (kp_pair_l k) :=
  ⟪∃ b Y, KP.succ0_sat_l(b,a) ∧ Relative.ja_value_sat_l(T,b,Y) ∧
    ∃ i ∈ η, ∃ f ∈ Y, Formula.satisfies_isInjectionFromTo_iff(f,η,i)⟫

/-- η 在 X 上仍是基数，而 X 的下一步首次出现把 η 压到真初段的单射。 -/
def Dj_seed_drop_d (k : M.Models KP) (T η d : M.Domain) : Prop :=
  ∃ a X Y i f, M.MemberSubset η a ∧ M.mem a d ∧ Relative.Ja_value_d T a X ∧
    Jh_step_d X Y ∧ Dj_no_collapse_d k η X ∧ M.mem i η ∧ M.mem f Y ∧ M.IsSetInjectionFromTo (kp_pair_l k) f η i

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private theoremₛ dj_seed_step_l {a Y f i} (oa : M.IsOrdinal a)
    {X} (lx : Relative.Ja_value_d T a X) (step : Jh_step_d X Y) (ie : M.mem i η)
    (fy : M.mem f Y) (inj : M.IsSetInjectionFromTo I f η i) : Dj_seed_step_d k T η a := by
  obtain_dep ⟨b, _, next⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨W, lw⟩ := Relative.ja_value_exists_l T K b
  have eq := jh_step_unique_l K step (Relative.ja_successor_l T K oa next lx lw)
  exact ⟨b, W, next, lw, i, ie, f, eq ▸ fy, inj⟩

theoremₛ dj_seed_drop_l {v f} (oe : M.IsOrdinal η) (od : M.IsOrdinal d)
    (ll : Relative.Ja_value_d T η L) (lh : Relative.Ja_value_d T d H) (low : Dj_no_collapse_d k η L)
    (ve : M.mem v η) (fh : M.mem f H) (inj : M.IsSetInjectionFromTo I f η v) :
    Dj_seed_drop_d k T η d := by
  have base : Dj_no_collapse_d k η T := fun i ie g gt => low i ie g (Relative.ja_seed_l T K ll g gt)
  rcases (Relative.ja_equation_l T K lh f).mp fh with ft | ⟨r, rd, P, lp, Q, step, fq⟩
  · exact (base v ve f ft inj).elim
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => η), fun _ => T⟩
  let φ : UnarySchema 2 := ⟨closedₛ dj_seed_step_m (.bound 1) (.bound 2) .newest⟩
  have sat a : φ.denote ρ a ↔ Dj_seed_step_d k T η a := readₛ dj_seed_step_sat_l k ..
  have hit := (sat r).mpr (dj_seed_step_l Z (od.mem rd) lp step ve fq inj)
  obtain_dep ⟨a, oa, h, min⟩ := ZF.ordinal_min_l Z φ ρ (od.mem rd) hit
  have ad : M.mem a d := by
    rcases KP.ordinal_trichotomy_l k oa (od.mem rd) with eq | lt | gt
    · exact eq.symm ▸ rd
    · exact od.transitive r rd a lt
    · exact (min r gt hit).elim
  obtain_dep ⟨b, Y, next, ly, i, ie, g, gy, gi⟩ := (sat a).mp h
  obtain_dep ⟨X, lx⟩ := Relative.ja_value_exists_l T K a
  have move := Relative.ja_successor_l T K oa next lx ly
  have ea : M.MemberSubset η a := by
    rcases KP.ordinal_trichotomy_l k oe oa with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact oa.transitive η lt
    · have sub : M.MemberSubset b η := fun n hn => ((next n).mp hn).elim (oe.transitive a gt n)
        (fun eq => (Z.1.eq_of_same_members n a eq).symm ▸ gt)
      exact (low i ie g (Relative.ja_mono_l T K sub ly ll g gy) gi).elim
  refine ⟨a, X, Y, i, g, ea, ad, lx, move, ?_, ie, gy, gi⟩
  intro u ue z zx zu
  rcases (Relative.ja_equation_l T K lx z).mp zx with zt | ⟨c, ca, R, lr, S, push, zs⟩
  · exact base u ue z zt zu
  · exact min c ca ((sat c).mpr (dj_seed_step_l Z (oa.mem ca) lr push ue zs zu))

section
variable (C : M.Models ZFC) {ω μ δ κ τ B j A : M.Domain} {Φ : List Lr_formula}
local_alias "z" => ZFC.models_zf_l C
local_alias "p" => ZF.modelsKP z
local_alias "D" => dj_core_model_l z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 只要底集有 K 中的像，η 处的相对层就能嵌入 τ 处的层，而 η 在 d
以下的某个后继步失去基数性。这里 d 是 v 在 K 中的后继。 -/
theoremₛ Dj_lift_d.seed_drop_l {v u q} {i θ U} (h : Dj_lift_d p ω μ δ κ τ η B j A Φ)
    (ut : u.val = τ) (ct : D.IsCardinal J u) (wv : M.mem ω v.val)
    (nq : D.IsHartogsNumber J q v) (ve : M.mem v.val η) (eq : M.mem η q.val)
    (iq : M.mem i q.val) (sub : M.MemberSubset q.val θ)
    (seed : Dj_local_seed_d p ω i θ T) (tt : Rd_entry_d T U j) (cu : Dj_core_d p ω U)
    (read : (⟨3, Relative.ja_value_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) :
    (∃ L N, Relative.Ja_value_d T η L ∧ Relative.Ja_value_d U τ N ∧ Rd_entry_d L N j) ∧
      Dj_seed_drop_d p T η q.val := by
  obtain_dep ⟨L, ll⟩ := Relative.ja_value_exists_l T (ZF.models_kpi_l z) η
  obtain_dep ⟨N, ln, lv, cn⟩ := h.seed_map_l z hw read tt cu ll
  refine ⟨⟨L, N, ll, lv, ln⟩, ?_⟩
  have im := dj_core_inner_l z ω
  have oq := (KP.kp_ord_image_l l p Subtype.val im.inj im.full).mp nq.1
  let e : D.Domain := ⟨η, dj_core_ordinal_l z η h.height⟩
  obtain_dep ⟨f, inj⟩ := (nq.2 e (nq.1.mem eq)).mp eq
  have raw := KP.kp_injection_image_l l p Subtype.val im.inj im.full inj
  obtainₛ Q, sq := ⟪η ×ₖ η⟫
  have red : Dj_reduce_card_d p η v.val f.val := .inl raw
  have wq := oq.transitive η eq ω (h.height.transitive _ ve ω wv)
  have hf := dj_bounded_hered_l C hw wq (nq.isCardinal W J) (v := e) eq sq f.property
    (.inr (red.graph_l z h.height ve sq))
  obtain_dep ⟨H, region, lh⟩ := seed.level_l C hw wq (nq.isCardinal W J) iq sub
  exact dj_seed_drop_l z h.height oq ll lh (h.no_collapse_l z hw ut ct ln cn) ve ((region _).mpr hf) raw

end

end YesMetaZFC.SetTheory.InnerModel
