import YesMetaZFC.Model.SetTheory.Multiverse.IteratedObserver

/-! # 在观察者的复宇宙中实现完整标准理论

有限片段的存在沿初等性进入观察者。完整理论的迹属于观察者的标准系统时，
在同一个内部世界族中对片段长度作溢出。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics Model.SmallGraph Surface GhTruth
open Logic FirstOrder Automation.SyntaxNatCoding
universe u
local_alias "enc" => formula_encode pure_symbols_l
variable {H : SetTheory.Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

variable (φ : FirstOrder.Sentence ℒ) in
set_predicate Mv_finite_witness_d[φ] / mv_finite_witness_m[φ] (ω p) in H using I, E :=
  ⟪∃ c X R, zc_model_sat_l(ω,c,X,R) ∧ Mv_family_formula_d(p,c) ∧
    Mv_rel_formula_d[⟨proj_m φ,proj_closed_l φ rfl⟩] (X,R,rowₛ[])⟫

theorem mv_finite_witness_read_l (B : Mv_bg_m.{u}) (p : B.model.Domain) (φ : FirstOrder.Sentence ℒ) :
    Mv_finite_witness_d B.pair_l φ B.omega p ↔
      ∃ K : B.world_m, Mv_family_formula_d B.pair_l p K.code ∧ K.zfc_d B.omega ∧ φ.TrueIn (native_l K) := by
  have truth (K : B.world_m) (z : K.zfc_d B.omega) :
      Mv_rel_formula_d B.pair_l ⟨proj_m φ,proj_closed_l φ rfl⟩ K.carrier K.rel Fin.elim0 ↔
        φ.TrueIn (native_l K) := by
    obtain ⟨a⟩ := K.native_l.nonempty
    have r := mv_rel_formula_read_l B.pair_l K ⟨proj_m φ,proj_closed_l φ rfl⟩ a Fin.elim0
    have eq : (fun i : Fin 0 => (Fin.elim0 i : K.native_l.Domain).val) = Fin.elim0 :=
      funext fun i => i.elim0
    have move := congrArg (Mv_rel_formula_d B.pair_l ⟨proj_m φ,proj_closed_l φ rfl⟩ K.carrier K.rel) eq
    exact (Iff.of_eq move.symm).trans (r.trans (proj_sentence_l (B.models_l z).1 φ ⟨Fin.elim0,fun _ => a⟩))
  exact ⟨fun ⟨c,X,R,z,h,t⟩ => ⟨⟨c,X,R,z.model⟩,h,z,(truth ⟨c,X,R,z.model⟩ z).mp t⟩,
    fun ⟨K,h,z,t⟩ => ⟨K.code,K.carrier,K.rel,z,h,(truth K z).mpr t⟩⟩

private theorem gh_finite_conj_l {M : FirstOrder.Structure.{0,0,0,u} ℒ} (L : List (FirstOrder.Sentence ℒ)) :
    (L.foldr FirstOrder.Formula.conj .truth).TrueIn M ↔ ∀ φ ∈ L, φ.TrueIn M := by
  induction L with
  | nil =>
    constructor
    · intro _ _ h
      cases h
    · intro _
      trivial
  | cons φ L ih =>
    change (φ.TrueIn M ∧ (L.foldr FirstOrder.Formula.conj .truth).TrueIn M) ↔
      ∀ ψ ∈ φ :: L, ψ.TrueIn M
    rw [ih]
    exact ⟨fun ⟨h,k⟩ a m => (List.mem_cons.mp m).elim (· ▸ h) (k a),
      fun h => ⟨h φ List.mem_cons_self,fun a m => h a (List.mem_cons_of_mem _ m)⟩⟩

theorem gh_sg_observer_finite_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (V : Mv_bg_m.{u+1}) (p : SG_set.{u}) (q : V.model.Domain)
    (point : Gh_points_d sg_structure V.model (sp_cons p (sp_cons w Fin.elim0))
      (sp_cons q (sp_cons V.omega Fin.elim0)))
    (hp : ∀ a, Mv_family_formula_d (gh_sg_m hw).pair_l p a ↔ Gh_family_d (gh_sg_m hw) a)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (L : List (FirstOrder.Sentence ℒ)) (t : ∀ φ ∈ L, φ.TrueIn (native_l M)) :
    ∃ K : V.world_m, Mv_family_formula_d V.pair_l q K.code ∧ ∀ φ ∈ L, φ.TrueIn (native_l K) := by
  let φ := L.foldr FirstOrder.Formula.conj .truth
  have h := (mv_finite_witness_read_l (gh_sg_m hw) p φ).mpr
    ⟨M,(hp _).mpr hM,(gh_family_code_l M hM).1,(gh_finite_conj_l L).mpr t⟩
  let ρ : SetTheory.Env sg_structure 2 := ⟨sp_cons p (sp_cons w Fin.elim0),fun _ => p⟩
  let τ : SetTheory.Env V.model 2 := ⟨sp_cons q (sp_cons V.omega Fin.elim0),fun _ => q⟩
  have h₁ := (mv_finite_witness_sat_l (gh_sg_m hw).pair_l (gh_sg_m hw).zf.1 φ ρ (.bound 1) .newest).mpr h
  have h₂ := (point (mv_finite_witness_m φ (.bound 1) .newest)
      (mv_finite_witness_m_freeClosed φ _ _ rfl rfl) ρ.free τ.free).mp h₁
  obtain_dep ⟨K,hK,_,hφ⟩ := (mv_finite_witness_read_l V q φ).mp
    ((mv_finite_witness_sat_l V.pair_l V.zf.1 φ τ (.bound 1) .newest).mp h₂)
  exact ⟨K,hK,(gh_finite_conj_l L).mp hφ⟩

set_predicate Mv_family_prefix_d / mv_family_prefix_m (g:4 w z p a d) in H using I, E :=
  ⟪∃ c X R F b, smdl_sat_l(c,X,R) ∧ Mv_family_formula_d(p,c) ∧
    Formula.satisfies_isFunctionSpace_iff(F,w,X) ∧ b ∈ F ∧
    ∀ i ∈ d, i ∈ a → True_d(g,X,R,F,z,b,i,b)⟫

theorem gh_observer_theory_l (V : Mv_bg_m.{u}) (Z : V.model.Models ZFC) (ns : ¬ Omega_std_d V.omega)
    (p a : V.model.Domain) (M : SetTheory.Structure.{u})
    (t : ∀ n, Mv_trace_d a n ↔ Mv_type_d (FirstOrder.Env.empty (M := model_l M)) n)
    (finite : ∀ L : List (FirstOrder.Sentence ℒ), (∀ φ ∈ L, φ.TrueIn (model_l M)) →
      ∃ K : V.world_m, Mv_family_formula_d V.pair_l p K.code ∧ ∀ φ ∈ L, φ.TrueIn (native_l K)) :
    ∃ K : V.world_m, Mv_family_formula_d V.pair_l p K.code ∧
      ∀ φ : FirstOrder.Sentence ℒ, φ.TrueIn (native_l K) ↔ φ.TrueIn (model_l M) := by
  classical
  let I := V.pair_l
  let KP₀ := ZF.modelsKP V.zf
  obtain_dep ⟨v,hv⟩ := Classical.axiomOfChoice (num_exists_l KP₀)
  obtain_dep ⟨g,hg⟩ := decode_exists_l V Z hv
  let f (n : Nat) := GhSyntax.read_m [] [] [] VariableRenaming.id (n+1) n
  have num (K : V.world_m) {F b} (s : V.model.IsFunctionSpace I F V.omega K.carrier) (h : V.model.mem b F)
      (φ : FirstOrder.Sentence ℒ) :
      True_d I g K.carrier K.rel F (v 0) b (v (enc φ)) b ↔ φ.TrueIn (native_l K) :=
    truth_read_l (M := K) V.zf hg V.natural s h h FirstOrder.Env.empty
      (fun j => nomatch j) (fun j => nomatch j) φ
  have standard d (hd : Std_d d) : Mv_family_prefix_d I g V.omega (v 0) p a d := by
    obtain_dep ⟨n,dn⟩ := hd
    let L := ((List.range n).map f).filter (fun φ => decide (φ.TrueIn (model_l M)))
    have all φ (h : φ ∈ L) : φ.TrueIn (model_l M) := of_decide_eq_true (List.mem_filter.mp h).2
    obtain_dep ⟨K,hK,h⟩ := finite L all
    obtain_dep ⟨F,s,b,hb⟩ := senv_space_l I V.zf V.omega K.spec.2.1
    refine_pack ⟨K.code,K.carrier,K.rel,F,b,K.spec,hK,s,hb,fun i hi ia => ?_⟩
    obtain_dep ⟨k,ki⟩ := (num_members_l V.zf.1 dn).mp hi
    obtain_dep ⟨φ,e,m⟩ := (t k.val).mp ⟨i,ki,ia⟩
    have eq : f k.val = φ := by
      rw [← e]
      exact (GhSyntax.read_encode_l VariableRenaming.id φ (Nat.lt_succ_self _)).trans (GhSyntax.rename_id_l φ)
    have hφ : φ ∈ L := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,eq⟩,decide_eq_true m⟩
    have r : i = v (enc φ) := num_unique_l V.zf.1 (e.symm ▸ ki) (hv (enc φ))
    rw [r]
    exact (num K s hb φ).mpr (h φ hφ)
  let ρ : SetTheory.Env V.model 8 := ⟨fun i => [g 0,g 1,g 2,g 3,V.omega,v 0,p,a].get i,fun _ => a⟩
  let s : Fin 4 → Term 9 := fun i => .bound ⟨i.val+1,by omega⟩
  let F := mv_family_prefix_m s (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
  have cl : F.FreeClosed := by
    apply mv_family_prefix_m_freeClosed
    all_goals first | rfl | intro j; rfl
  let ψ : UnarySchema 8 := { code := closedₛ[cl] F }
  have read d : ψ.denote ρ d ↔ Mv_family_prefix_d I g V.omega (v 0) p a d := by
    have e : (fun j => (s j).eval (ρ.push d)) = g := by
      funext j
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    have r := mv_family_prefix_sat_l I V.zf.1 (ρ.push d) s (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    rw [e] at r
    exact (UnarySchema.read_open F cl ρ d).trans r
  obtain_dep ⟨S,hS⟩ := ZF.separation_exists_d V.zf ψ ρ V.omega
  obtain_dep ⟨d,hd,nd⟩ := std_overspill_l V.zf.1 V.natural ns (fun i h =>
    (hS i).mpr ⟨h.elim (fun n hn => num_mem_l V.zf.1 V.natural hn),(read i).mpr (standard i h)⟩)
  obtain_dep ⟨c,X,R,F,b,k,hK,s,hb,r⟩ := (read d).mp ((hS d).mp hd).2
  let K : V.world_m := ⟨c,X,R,k⟩
  have keep (φ : FirstOrder.Sentence ℒ) (h : φ.TrueIn (model_l M)) : φ.TrueIn (native_l K) := by
    obtain_dep ⟨i,ni,ia⟩ := (t (enc φ)).mpr ⟨φ,rfl,h⟩
    have i' := ns_above_l KP₀ V.natural ((hS d).mp hd).1 nd ⟨enc φ,hv (enc φ)⟩
    exact (num K s hb φ).mp (r _ i' (num_unique_l V.zf.1 ni (hv (enc φ)) ▸ ia))
  exact ⟨K,hK,fun φ => ⟨fun h => Classical.byContradiction fun e => (keep (.neg φ) e) h,keep φ⟩⟩

end YesMetaZFC.SetTheory.Multiverse
