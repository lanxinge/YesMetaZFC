import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClass

/-! # “有含可测基数的内模型”的一阶证书

取内模型中实际超滤的像作为 F。只在 J[F] 的子集和短序列上要求判定及完备性。
反过来对 F 取 J[F] 中的迹；不能预设 F 本身在 J[F] 中，也不能要求 F
决定背景的全部子集。所有层和短序列都按背景模型内部的序数计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u v
variable {M : Structure.{u}} {P : Structure.{v}} {ω κ F : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_measure_code_d / dj_measure_code_m (ω κ F) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(κ) ∧ ω ∈ κ ∧ κ ∈ F ∧ (∀ A ∈ F, A ⊆ κ) ∧
    proper_sat_d(F) ∧ Ed_nonprincipal_d(F) ∧
    (∀ A ∈ F, ∀ B ∈ F, ∃ T ∈ F, T ⊆ A ∧ T ⊆ B) ∧
    (∀ A ∈ F, ∀ B, Ja_member_d(F,B) → A ⊆ B → B ⊆ κ → B ∈ F) ∧
    (∀ A B, Ja_member_d(F,A) → Ja_member_d(F,B) → A ⊆ κ →
      (∀ x, x ∈ B ↔ x ∈ κ ∧ x ∉ A) → A ∈ F ∨ B ∈ F) ∧
    (∀ μ ∈ κ, ∀ f, Ja_member_d(F,f) → fn0_sat_l(μ,F,f) →
      ∃ T ∈ F, ∀ x ∈ T, Ed_all_d(μ,F,f,x))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

include Z in
theoremₛ Im_d.predicate_preimage_l {e} (h : Im_d (M := M) (N := P) e)
    (W : P.Models ZF) {U : P.Domain} {x} (hx : Ja_member_d (e U) x) : ∃ y, e y = x := by
  obtain_dep ⟨a,Y,oa,lev,xy⟩ := hx
  obtain_dep ⟨b,rfl⟩ := h.ord a oa
  obtain_dep ⟨T,ht⟩ := ja_value_exists_l (ZF.models_kpi_l W) U b
  have eq := ja_value_unique_l (ZF.models_kpi_l Z) lev (ht.image_l e h.inj h.full)
  exact h.under_l (eq ▸ xy : M.mem x (e T))

theoremₛ Im_measurable_d.code_l (hw : M.IsOmega ω) (meas : Im_measurable_d Z) :
    ∃ κ F, Dj_measure_code_d ω κ F := by
  obtain_dep ⟨N,e,C,cl,d,card,w,U,wo,wk,ultra,non,cc⟩ := meas
  let W := ZFC.models_zf_l C
  let l := ZF.modelsKP W
  have h := cl.inner_l
  have ew := KP.kp_omega_image_eq_l l k e h.inj h.full wo hw
  refine ⟨e d,e U,(KP.kp_ord_image_l l k e h.inj h.full).mp card.1,ew ▸ h.mem_l.mpr wk,
    h.mem_l.mpr ultra.1.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A au x xa
    obtain_dep ⟨a,ah,rfl⟩ := (h.full U A).mp au
    obtain_dep ⟨y,yh,rfl⟩ := (h.full a x).mp xa
    exact h.mem_l.mpr (ultra.1.1 a ah y yh)
  · intro A au
    obtain_dep ⟨a,ah,rfl⟩ := (h.full U A).mp au
    obtain_dep ⟨x,xa⟩ := ultra.2.1 a ah
    exact ⟨e x,h.mem_l.mpr xa⟩
  · intro x S sing su
    obtain_dep ⟨s,sh,rfl⟩ := (h.full U S).mp su
    obtain_dep ⟨y,rfl⟩ := h.under_l ((sing x).mpr rfl)
    exact non y s (fun z => h.mem_l.symm.trans ((sing (e z)).trans h.inj.eq_iff)) sh
  · intro A au B bu
    obtain_dep ⟨a,ah,rfl⟩ := (h.full U A).mp au
    obtain_dep ⟨b,bh,rfl⟩ := (h.full U B).mp bu
    obtain_dep ⟨t,tu,ta,tb⟩ := ultra.1.2.2.2 a b ah bh
    refine ⟨e t,h.mem_l.mpr tu,?_,?_⟩
    · intro x hx
      obtain_dep ⟨y,yh,rfl⟩ := (h.full t x).mp hx
      exact h.mem_l.mpr (ta y yh)
    · intro x hx
      obtain_dep ⟨y,yh,rfl⟩ := (h.full t x).mp hx
      exact h.mem_l.mpr (tb y yh)
  · intro A au B jb ab bd
    obtain_dep ⟨a,ah,rfl⟩ := (h.full U A).mp au
    obtain_dep ⟨b,rfl⟩ := h.predicate_preimage_l Z W jb
    exact h.mem_l.mpr (ultra.1.2.2.1 a b ah
      (fun x hx => h.mem_l.mp (ab _ (h.mem_l.mpr hx)))
      (fun x hx => h.mem_l.mp (bd _ (h.mem_l.mpr hx))))
  · intro A B ja jb ad diff
    obtain_dep ⟨a,rfl⟩ := h.predicate_preimage_l Z W ja
    obtain_dep ⟨b,rfl⟩ := h.predicate_preimage_l Z W jb
    obtainₛ D,power := ⟪𝒫(d)⟫
    have dec := maximal_decides_d l power ultra (B := a) (C := b)
      (fun x hx => h.mem_l.mp (ad _ (h.mem_l.mpr hx)))
      (fun x => h.mem_l.symm.trans ((diff (e x)).trans
        (and_congr h.mem_l (not_congr h.mem_l))))
    exact dec.imp h.mem_l.mpr h.mem_l.mpr
  · intro μ mk f jf fn
    obtain_dep ⟨m,md,rfl⟩ := (h.full d μ).mp mk
    obtain_dep ⟨g,rfl⟩ := h.predicate_preimage_l Z W jf
    let σ : Env N 3 := ⟨fun i => [m,U,g].get i, fun _ => m⟩
    have fg : Fn0_d m U g := (fn0_sat_l l.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e h.inj h.full (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) σ).mpr
        ((fn0_sat_l k.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)).mpr fn))
    obtain_dep ⟨t,tu,read⟩ := cc m md g fg
    refine ⟨e t,h.mem_l.mpr tu,?_⟩
    intro x hx
    obtain_dep ⟨y,yt,rfl⟩ := (h.full t x).mp hx
    let ρ : Env N 4 := ⟨fun i => [m,U,g,y].get i, fun _ => y⟩
    exact (ed_all_sat_l k.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e h.inj h.full
        (ed_all_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
          ((ed_all_sat_l l.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr ((read y).mp yt).2))

local_alias "N" => ja_model_l Z F

theoremₛ Dj_measure_code_d.inner_l (hw : M.IsOmega ω) (code : Dj_measure_code_d ω κ F) :
    Im_measurable_d Z := by
  obtain_dep ⟨ok,wk,top,bounds,proper,non,meet,up,dec,cc⟩ := code
  obtain_dep ⟨U,ju,read,_⟩ := ja_union_trace_l Z F
  let d : N.Domain := ⟨κ,ja_member_ordinal_l Z F ok⟩
  let u : N.Domain := ⟨U,ju⟩
  let W := ja_model_zf_l Z F
  let l := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have sub {A B : N.Domain} (ab : N.MemberSubset A B) : M.MemberSubset A.val B.val :=
    fun x hx => ab ⟨x,A.property.transitive_l Z hx⟩ hx
  have mem (A : N.Domain) : N.mem A u ↔ M.mem A.val F :=
    (read A.val).trans (and_iff_left A.property)
  have max : Maximal_d d u := by
    apply maximal_of_decides_d l
    · refine ⟨fun A au x xa => bounds A.val ((mem A).mp au) x.val xa,(mem d).mpr top,?_,?_⟩
      · intro A B au ab bd
        exact (mem B).mpr (up _ ((mem A).mp au) _ B.property (sub ab) (sub bd))
      intro A B au bu
      obtain_dep ⟨t,tf,ta,tb⟩ := meet _ ((mem A).mp au) _ ((mem B).mp bu)
      obtainₛ T, inter := ⟪x ∈ A | x ∈ B⟫ via₀ W
      have td : N.MemberSubset T d :=
        fun x hx => bounds _ ((mem A).mp au) x.val ((inter x).mp hx).1
      have tt : M.MemberSubset t T.val := fun x hx =>
        (inter ⟨x,A.property.transitive_l Z (ta x hx)⟩).mpr ⟨ta x hx,tb x hx⟩
      exact ⟨T,(mem T).mpr (up _ tf _ T.property tt (sub td)),fun x hx => ((inter x).mp hx).1,
        fun x hx => ((inter x).mp hx).2⟩
    · intro A au
      obtain_dep ⟨x,xa⟩ := proper _ ((mem A).mp au)
      exact ⟨⟨x,A.property.transitive_l Z xa⟩,xa⟩
    · intro A B ad diff
      refine Or.imp (mem A).mpr (mem B).mpr (dec _ _ A.property B.property (sub ad) ?_)
      intro x
      exact ⟨fun xb => (diff ⟨x,B.property.transitive_l Z xb⟩).mp xb,
        fun hx => (diff ⟨x,d.property.transitive_l Z hx.1⟩).mpr hx⟩
  have np : Ed_nonprincipal_d u := by
    intro x S sing su
    refine non x.val S.val ?_ ((mem S).mp su)
    intro y
    exact ⟨fun hy => congrArg e ((sing ⟨y,S.property.transitive_l Z hy⟩).mp hy),
      fun eq => eq.symm ▸ (show M.mem x.val S.val from (sing x).mpr rfl)⟩
  have complete : Ed_complete_d d d u := by
    intro μ mk f fn
    have ff : Fn0_d μ.val U f.val := fn0_of_function_l k
      (KP.kp_function_from_to_image_l l k e ei (ja_full_l Z F) (fn0_function_l l fn))
    have uf : M.MemberSubset U F := fun x hx => ((read x).mp hx).1
    obtain_dep ⟨t,tf,lower⟩ := cc μ.val mk f.val f.property (ff.mono_target_l uf)
    obtainₛ T, inter := ⟪x ∈ d | Ed_all_d(μ,u,f,x)⟫ via₀ W
    have td : N.MemberSubset T d := fun x hx => ((inter x).mp hx).1
    refine ⟨T,(mem T).mpr (up _ tf _ T.property ?_ (sub td)),inter⟩
    intro x hx
    have xd := bounds _ tf x hx
    let y : N.Domain := ⟨x,d.property.transitive_l Z xd⟩
    have ea : Ed_all_d μ.val U f.val x :=
      fun i hi s su is' => lower x hx i hi s (uf s su) is'
    let η : Env N 4 := ⟨fun i => [μ,u,f,y].get i, fun _ => y⟩
    let ψ := ed_all_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have abs := delta0_image_l (M := N) (N := M) e ei (ja_full_l Z F) (φ := ψ) (ed_all_delta_l ..) η
    exact (inter y).mpr ⟨xd,(ed_all_sat_l l.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      (abs.mpr ((ed_all_sat_l Z.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr ea))⟩
  obtainₛ w,wo := ⟪ωₛ[N]⟫
  have od := (KP.kp_ord_image_l l k e ei (ja_full_l Z F) (a := d)).mpr ok
  have eq := KP.kp_omega_image_eq_l l k e ei (ja_full_l Z F) wo hw
  exact ⟨N,e,ja_model_zfc_l Z F,ja_class_l Z F,d,ed_cardinal_l (kp_pair_l l) W od max np complete,
    w,u,wo,show M.mem (e w) κ from eq.symm ▸ wk,max,np,complete⟩

theoremₛ dj_measurable_iff_l (hw : M.IsOmega ω) :
    Im_measurable_d Z ↔ ∃ κ F, Dj_measure_code_d ω κ F := by
  refine ⟨Im_measurable_d.code_l Z hw,?_⟩
  rintro ⟨_,_,code⟩
  exact code.inner_l Z hw

end YesMetaZFC.SetTheory.InnerModel
