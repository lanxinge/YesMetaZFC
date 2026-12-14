import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStagePullback
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension

/-! # 遗漏壳中共同层分支的同时选择

先选层的真实测度迹，再把载体和迹交给同一次取壳。取壳可能经过
完整壳的延伸；所要求的参数、反射式和层原像均在最后一张图上。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U Y V R T Q S P E F : M.Domain}
  {Φ : List Lr_formula}
section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

/-- 在临界点以下，K 中的有界码若被秩段遗漏，也必被整个源壳遗漏。 -/
theoremₛ Dj_lift_d.absent_code_l {b x}
    (bk : M.mem b κ) (sq : M.IsCartesianProduct I Q b b)
    (cx : Dj_core_d k ω x) (loc : M.MemberSubset x b ∨ M.MemberSubset x Q)
    (out : ¬ M.mem x A) : ¬ M.mem x B := by
  intro xb
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,f,_⟩ := m.graph
  apply out
  apply g.low_code_l Z hw (g.height.transitive κ g.above b bk) sq loc _ cx
  rcases loc with sub | sub
  · exact f.fixed_subset_l Z hw m.trans tr src dst (g.fixed b bk)
      (fun a ab => g.fixed a (g.limit.1.transitive b bk a ab)) xb sub
  · obtain ⟨qq,pt⟩ := g.fixed_square_l Z hw bk sq
    exact f.fixed_subset_l Z hw m.trans tr src dst qq pt xb sub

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

/-- i 是此壳最早的遗漏基数，d 是其 K 后继。X 容纳整个 K 的 H(i)，
而有一个 K 中的 i-码在目标 Y 中、却不在 X 中。 -/
def Dj_stage_front_d (p : M.Models KP) (ω μ δ κ η B j A S X Y i d : M.Domain) : Prop :=
  M.mem ω i ∧ M.MemberSubset μ i ∧ M.MemberSubset i κ ∧ M.mem κ d ∧
  M.MemberSubset d δ ∧ (M.mem i κ → d = δ) ∧
  Dj_fixed_d p ω i j A ∧ Dj_prior_d p ω i X ∧
  (∀ x, Dj_hered_d p ω i x → M.mem x X) ∧
  (∃ Q x, M.IsCartesianProduct (kp_pair_l p) Q i i ∧
    (M.MemberSubset x i ∨ M.MemberSubset x Q) ∧ Dj_core_d p ω x ∧ M.mem x Y ∧
    ¬ M.mem x A ∧ ¬ M.mem x X ∧ (M.mem i κ → ¬ M.mem x B)) ∧
  Dj_tight_d p ω i κ η d j S

section
variable (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf wm hd bad g

theoremₛ Dj_reduction_d.stage_front_l
    (read : (⟨2,dj_compress_m .newest (.bound 1),by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (s : Dj_local_stage_d k ω δ Y V) (xy : Rd_entry_d X Y j) (out : ¬ Dj_agree_d k ω κ Q A) :
    ∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
      Dj_stage_front_d k ω μ δ κ η B j A S X Y i.val d.val := by
  let t : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have im := dj_core_inner_l Z ω
  have ct := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := t) (hd.isCardinal Z I)
  have h := g.toDj_lift_d
  have wd := hd.1.transitive κ g.upper ω (g.limit.1.transitive μ g.lower ω wm)
  have run {i d : D.Domain} (ci : D.IsCardinal J i) (nd : D.IsHartogsNumber J d i)
      (mi : μ = i.val ∨ M.mem μ i.val) (ik : M.MemberSubset i.val κ)
      (kd : M.mem κ d.val) (ident : M.mem i.val κ → d.val = δ)
      (prior : Dj_prior_d k ω i.val A) (fix : Dj_fixed_d k ω i.val j A)
      {L} (sq : M.IsCartesianProduct I L i.val i.val) (miss : Dj_missing_d k ω i.val L A) :
      Dj_stage_front_d k ω μ δ κ η B j A S X Y i.val d.val := by
    have oi := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ci.1
    have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp nd.1
    have wi : M.mem ω i.val := mi.elim (fun eq => eq ▸ wm) (fun p => oi.transitive μ p ω wm)
    have ie := ordinal_down_l k oi g.height ik g.above
    have id' := hd.1.transitive η (h.below_l Z hd) _ ie
    have sub : M.MemberSubset d.val δ := by
      rcases KP.ordinal_trichotomy_l k od hd.1 with eq | lt | gt
      · exact eq ▸ fun _ p => p
      · exact hd.1.transitive _ lt
      · exact (ZF.cardinal_not_le_member_l J W (μ := i) ct id' ((nd.2 t ct.1).mp gt)).elim
    refine ⟨wi,mi.elim (fun eq => eq ▸ fun _ p => p) (oi.transitive μ),ik,kd,sub,ident,fix,?_,?_,?_,
      h.tight_l C hw hd rfl (bad.cardinal_l Z hw inf.1.1) wi ci nd ie fix s
        g.basis g.pool g.span read sq miss⟩
    · intro a ai H prod x cx loc
      exact (h.stage_code_iff_l C hw hd wm s xy (ik a ai) prod loc).mpr
        (prior a ai H prod x cx loc)
    · intro x hx
      have xx := (fix x hx).2
      obtain_dep ⟨L',u,ui,rest⟩ := hx
      exact (g.toLr_map_d.mem_l Z hw xx xy).mpr (s.2.2.2 x
        ⟨L',u,hd.1.transitive _ id' u ui,rest⟩)
    · obtain_dep ⟨x,cx,loc,na⟩ := miss
      exact ⟨L,x,sq,loc,cx,s.2.2.2 x (dj_bounded_hered_l C hw wd ct (v := i) id' sq cx loc),
        na,fun hx => na (h.stage_code_l C hw s xy ie sq loc hx),
        fun lt => h.absent_code_l Z hw lt sq cx loc na⟩
  rcases g.cases with ⟨i,ik,ci,nd,mi,prior,fix,_,_,x,cx,sub,na⟩ |
      ⟨_,⟨w,wk,cw⟩,prior,fix,(⟨miss,i,d,_,ik,nd,_⟩ | agree)⟩
  · obtainₛ L, sq := ⟪i.val ×ₖ i.val⟫
    exact ⟨i,t,ci,nd,run ci nd mi (g.limit.1.transitive _ ik) g.upper (fun _ => rfl)
      prior fix sq ⟨x,cx,.inl sub,na⟩⟩
  · have eq : w = i := Subtype.ext (wk.trans ik.symm)
    have ci : D.IsCardinal J i := eq ▸ cw.1
    have lt : D.mem i d := (nd.2 i ci.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
    exact ⟨i,d,ci,nd,run ci nd (ik.symm ▸ .inr g.lower) (ik ▸ fun _ p => p)
      (ik ▸ (show M.mem i.val d.val from lt)) (fun p => (KP.mem_irrefl_d k κ (ik ▸ p)).elim)
      (ik.symm ▸ prior) (ik.symm ▸ fix) (ik.symm ▸ g.square) (ik.symm ▸ miss)⟩
  · exact (out agree.1).elim

end

variable (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I R μ)
include hw inf wm hd bad no extra

theoremₛ Dj_failure_d.stage_hull_l (s : Dj_local_stage_d k ω δ Y V) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y T → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A ∧
      ∃ X W' H, Ra_cut_d V Y H ∧ Rd_entry_d X Y j ∧ Rd_entry_d W' H j ∧
        Dj_core_d k ω X ∧ Dj_core_d k ω W' ∧ M.MemberSubset W' X ∧ Dj_iterable_d k κ X W' ∧
        (∀ b, M.mem b κ → ∀ q, M.IsCartesianProduct I q b b → ∀ x,
          (M.MemberSubset x b ∨ M.MemberSubset x q) → (M.mem x X ↔ M.mem x A)) ∧
        ∃ i d : D.Domain, D.IsCardinal J i ∧ D.IsHartogsNumber J d i ∧
          Dj_stage_front_d k ω μ δ κ η B j A S X Y i.val d.val := by
  obtain_dep ⟨H,cut,sub,st⟩ := s.trace_l Z hw
  obtainₛ R₁, add := ⟪R ∪ {Y}⟫
  obtainₛ R₂, put := ⟪R₁ ∪ {H}⟫
  have small := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put
  let p : Lr_formula := ⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  let q : Lr_formula := ⟨2,dj_compress_m .newest (.bound 1),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,g,cover,hit,out⟩ :=
    bad.missing_hull_l C hw inf wm hd no small (p :: q :: Φ)
  have keep y hy := hit y ((put y).mpr (.inl hy))
  obtain_dep ⟨X,xy⟩ := keep Y ((add Y).mpr (.inr rfl))
  obtain_dep ⟨W',uv⟩ := hit H ((put H).mpr (.inr rfl))
  obtain ⟨cx,cw,wx,it⟩ := g.toDj_hull_map_d.stage_pull_l Z hw (List.mem_cons_self ..) st sub xy uv
  have old := g.toDj_lift_d.restrict_l (Ψ := Φ)
    (fun _ hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  exact ⟨κ,η,B,j,A,Q,U,S,P,E,F,{g with toDj_lift_d := old},cover,
    fun y hy => keep y ((add y).mpr (.inl hy)),out,X,W',H,cut,xy,uv,cx,cw,wx,it,
    fun _ bk _ sq _ loc => g.toDj_lift_d.stage_code_iff_l C hw hd wm st xy bk sq loc,
    g.stage_front_l C hw inf wm hd bad (List.mem_cons_of_mem _ (List.mem_cons_self ..)) st xy out⟩

end YesMetaZFC.SetTheory.InnerModel
