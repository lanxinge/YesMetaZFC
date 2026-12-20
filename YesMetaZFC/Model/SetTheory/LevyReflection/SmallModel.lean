import YesMetaZFC.Model.SetTheory.LevyReflection.Hereditary
import YesMetaZFC.Model.SetTheory.LevyReflection.High
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 带指定公式反射的小传递模型

从反射层的初等壳取得小传递 KP 模型和实际内部逆坍塌图。
传递载体上的全部成员归纳由背景分离和正则性给出。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

theoremₛ rt_model_full_l {B} (tr : M.TransitiveSet B)
    (ne : Nonempty {x // M.mem x B}) (a : (rt_model_l B ne).Domain) (x : M.Domain) :
    M.mem x a.val ↔ ∃ b, (rt_model_l B ne).mem b a ∧ b.val = x :=
  ⟨fun h => ⟨⟨x, tr a.val a.property x h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩

theoremₛ rt_model_kpi_l (Z : M.Models ZF) .. (tr ne) (kp : (rt_model_l B ne).Models KP) :
    (rt_model_l B ne).Models KPi := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let N := rt_model_l B ne
  obtain_dep ⟨c, R, hm, hr⟩ := smdl_membership_l I Z (X := B)
    (ne.elim fun x => ⟨x.val, x.property⟩)
  have h : Smem_d I c B R := ⟨hm, hr⟩
  refine KPi.models_iff_l.mpr ⟨kp, ?_⟩
  intro n φ ρ step x
  let η := (image_env_l (M := N) (N := M) Subtype.val ρ).push B
  let e (i : Fin (n+1)) : Term (n+2) := .bound (Fin.cases 0 (fun j => j.succ.succ) i)
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ φ.code.closed _ _ rfl (fun _ => rfl)] lr_rel_m φ.code.erase (.bound 1) e }
  have sat (a : N.Domain) : ψ.denote η a.val ↔ φ.denote ρ a := by
    apply (UnarySchema.denote_iff ψ η a.val).trans
    apply Iff.trans _ (UnarySchema.denote_iff φ ρ a).symm
    simp only [schema_read, ψ]
    exact (lr_rel_decode_l I hm hr tr φ.code.erase φ.code.closed
      ⟨(ρ.push a).bound, ρ.free⟩ (η.push a.val) (.bound 1) e rfl
        (Fin.cases rfl (fun _ => rfl))).trans (smem_formula_l I h ne _ (ρ.push a)).symm
  obtain_dep ⟨D, sep⟩ := ZF.separation_exists_d Z ψ η B
  apply Classical.byContradiction
  intro no
  obtainₛ E, diff := ⟪z ∈ B | z ∉ D⟫
  obtain_dep ⟨a, ha, min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (set := E) ⟨x.val, (diff x.val).mpr ⟨x.property, fun d => no ((sat x).mp ((sep x.val).mp d).2)⟩⟩
  obtain ⟨ab, nd⟩ := (diff a).mp ha
  apply nd
  refine (sep a).mpr ⟨ab, (sat ⟨a, ab⟩).mpr (step _ ?_)⟩
  intro y hy
  apply (sat y).mp
  apply Classical.byContradiction
  intro hn
  exact min y.val ((diff y.val).mpr ⟨y.property, fun d => hn ((sep y.val).mp d).2⟩) hy

/-- 反射由集合图见证；保留实际的两个隶属结构，供以后限制到带谓词的子结构。 -/
structure Lr_map_d (k : M.Models KP) (ω B j : M.Domain) (Φ : List Lr_formula) : Prop where
  trans : M.TransitiveSet B
  omega : M.mem ω B
  native : (rt_model_l B ⟨⟨ω, omega⟩⟩).Models KPi
  graph : ∃ c R d V S, M.TransitiveSet V ∧ Smem_d (kp_pair_l k) c B R ∧
    Smem_d (kp_pair_l k) d V S ∧ Smap_d (kp_pair_l k) ω c d B V j ∧
    ∀ q ∈ Φ, Lr_reflect_d q.2.val V

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 初等壳给出反射图，并保留图到该壳的满射性。选壳时可以另行控制其交迹。 -/
theoremₛ ZFC.lr_map_of_hull_l {ω δ V d S b Y Q} {Φ : List Lr_formula}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) (wd : M.mem ω δ) (hh : H_d I δ V)
    (tv : M.TransitiveSet V) (dst : Smem_d I d V S) (sy : Ssub_d I d b V S Y Q)
    (elem : Selem_d I ω d b) (refl : ∀ p ∈ Φ, Lr_reflect_d p.2.val V)
    (sub : M.MemberSubset ω Y) (wa : M.mem ω Y) :
    ∃ B j, Lr_map_d k ω B j Φ ∧ M.IsSetBijectionFromTo I j B Y ∧
      ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j → (M.mem x y ↔ M.mem u v) := by
  obtain_dep ⟨B, F, j, c, R, tr, iso, bij, inv, src, graph⟩ := selem_collapse_l Z hw tv dst sy elem
  have rel x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v :=
    (iso.member u v x y ((inv u x).mp xu) ((inv v y).mp yv)).symm
  obtain_dep ⟨_, fix⟩ := mem_embedding_fixed_l Z tr bij.1 rel (hw.isOrdinal k).transitive
    (fun x hx => (bij.2 x (sub x hx)).imp fun _ h => h.2)
  obtain_dep ⟨w, wb, wj⟩ := bij.2 ω wa
  have eq : w = ω := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yw
      obtain_dep ⟨u, _, yu⟩ := bij.1.1.2.2 y (tr w wb y yw)
      have uw := (rel y w u ω yu wj).mp yw
      exact (bij.1.2 y u u yu (fix u uw)).symm ▸ uw
    · intro yw
      exact (rel y w y ω (fix y yw) wj).mpr yw
  subst w
  let ne : Nonempty {x // M.mem x B} := ⟨⟨ω, wb⟩⟩
  have mdl := mh_collapse_kp_l C hw lim wd hh dst src tr graph
  have kp : (rt_model_l B ne).Models KP := by
    refine ⟨rt_model_ext_l Z.1 tr ne, fun s hs => ?_⟩
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (smem_formula_l I src ne s.formula ⟨Fin.elim0, f⟩).mpr
      ((Structure.satisfiesSentence_iff _ s).mp (mdl.2 s hs) f)
  exact ⟨B,j,⟨tr,wb,rt_model_kpi_l Z tr ne kp,⟨c,R,d,V,S,tv,src,dst,graph,refl⟩⟩,bij,rel⟩

end

theoremₛ ZFC.lr_small_model_l (C : M.Models ZFC) {ω μ A} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ)
    (Φ : List Lr_formula) (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) A μ)
    (sub : M.MemberSubset ω A) (wa : M.mem ω A) :
    let k := ZF.modelsKP (ZFC.models_zf_l C)
    ∃ B j, Lr_map_d k ω B j Φ ∧ M.CardinalLessOrEqual (kp_pair_l k) B μ ∧ Lr_trace_d k ω μ j ∧
      ∀ y, M.mem y A → ∃ x, M.mem x B ∧ Rd_entry_d x y j := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨δ, V, rank, lim, wd, hh, av, refl⟩ := ZFC.lr_hereditary_l C hw Φ A
  have tv := v_transitive_l I rank
  obtain_dep ⟨d, S, hs⟩ := smdl_membership_l I Z ⟨A, av⟩
  have dst : Smem_d I d V S := hs
  obtain_dep ⟨Y, b, Q, sy, cover, low, elem, trace⟩ := selem_high_hull_l I C hw inf tv dst.1 (tv A av) size
  obtain_dep ⟨B,j,m,bij,rel⟩ := ZFC.lr_map_of_hull_l C hw lim wd hh tv dst sy elem refl
    (fun x hx => cover x (sub x hx)) (cover ω wa)
  obtain_dep ⟨g, gi⟩ := low
  exact ⟨B,j,m,ZF.exists_compositionInjection Z I bij.1 gi,ZF.lr_trace_l Z hw m.trans bij rel trace,
    fun y hy => bij.2 y (cover y hy)⟩

end YesMetaZFC.SetTheory
