import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryWindowParameters
import YesMetaZFC.Model.SetTheory.Embedding.Theory

/-! # 四参数坏历史公式的字典序最小性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}}

set_predicate_rule il_original_bad := il_bad_original_sat_l
attribute [local simp] il_bad_original_m_freeClosed

variable (kp : M.Models KP) in
set_predicate Il_min_original_d / il_min_original_m (γ χ η J) in M using kp :=
  ⟪il_original_bad(γ,χ,η,J) ∧
    (∀ i ∈ γ, ∀ a b, ¬ il_original_bad(i,a,b,J)) ∧
    (∀ a ∈ χ, ∀ b, ¬ il_original_bad(γ,a,b,J)) ∧
    (∀ b ∈ η, ¬ il_original_bad(γ,χ,b,J))⟫

private theorem il_ordinal_least_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {n} (φ : UnarySchema n) (ρ : Env M n) {a : M.Domain} (oa : M.IsOrdinal a) (ha : φ.denote ρ a) :
    ∃ b, φ.denote ρ b ∧ ∀ c, M.mem c b → ¬ φ.denote ρ c := by
  obtain_dep ⟨A,oA,sa⟩ := KP.ordinal_successor_l kp oa
  obtain_dep ⟨S,cut⟩ := sep φ ρ A
  have bound : M.MemberSubset S A := fun b bS => ((cut b).mp bS).1
  obtain_dep ⟨b,bS,min⟩ := oA.wellOrder.least S bound ⟨a,(cut a).mpr ⟨sa.predecessor_mem,ha⟩⟩
  refine ⟨b,((cut b).mp bS).2,fun c cb hc => ?_⟩
  have cA := oA.transitive b (bound b bS) c cb
  rcases min c ((cut c).mpr ⟨cA,hc⟩) with eq | bc
  · exact KP.mem_irrefl_d kp b ((kp.1.eq_of_same_members b c eq).symm ▸ cb)
  · exact KP.mem_irrefl_d kp b (oA.wellOrder.linear.trans b (bound b bS) c cA b (bound b bS) bc cb)

private theorem il_original_ordinals_l (kp : M.Models KP) {γ χ η J : M.Domain}
    (h : Il_original_bad_d kp γ χ η J) :
    M.IsOrdinal γ ∧ M.IsOrdinal χ ∧ M.IsOrdinal η := by
  obtain_dep ⟨v,hv,_⟩ := h
  obtain_dep ⟨oγ,rχ,_,_,eχ,_⟩ := hv
  exact ⟨oγ,rχ.1.1,rχ.1.1.mem eχ⟩

/-- 逐坐标使用可分离的候选序数集。无需对三元组类施加集合替换或选择。 -/
theorem il_min_original_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {γ χ η J : M.Domain} (h : Il_original_bad_d kp γ χ η J) :
    ∃ i a b, Il_min_original_d kp i a b J := by
  let ρ : Env M 1 := ⟨fun _ => J,fun _ => J⟩
  let φ : UnarySchema 1 := {
    code := closedₛ[il_bad_original_m_freeClosed _ _ _ _ rfl rfl rfl rfl] .existsE (.existsE (il_bad_original_m (.bound 2) (.bound 1) .newest (.bound 3))) }
  have read i : φ.denote ρ i ↔ ∃ a b, Il_original_bad_d kp i a b J := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,il_bad_original_sat_l kp]
    rfl
  obtain_dep ⟨i,hi,min₀⟩ := il_ordinal_least_l kp sep φ ρ (il_original_ordinals_l kp h).1 ((read γ).mpr ⟨χ,η,h⟩)
  obtain_dep ⟨a,b,bad⟩ := (read i).mp hi
  let σ : Env M 2 := ⟨Fin.cases i (fun _ => J),fun _ => J⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ[il_bad_original_m_freeClosed _ _ _ _ rfl rfl rfl rfl] .existsE (il_bad_original_m (.bound 2) (.bound 1) .newest (.bound 3)) }
  have read' a : ψ.denote σ a ↔ ∃ b, Il_original_bad_d kp i a b J := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,il_bad_original_sat_l kp]
    rfl
  obtain_dep ⟨a',ha,min₁⟩ := il_ordinal_least_l kp sep ψ σ (il_original_ordinals_l kp bad).2.1 ((read' a).mpr ⟨b,bad⟩)
  obtain_dep ⟨b',bad'⟩ := (read' a').mp ha
  let τ : Env M 3 := ⟨fun j => [i,a',J].get j,fun _ => J⟩
  let ξ : UnarySchema 3 := {
    code := closedₛ[il_bad_original_m_freeClosed _ _ _ _ rfl rfl rfl rfl] il_bad_original_m (.bound 1) (.bound 2) .newest (.bound 3) }
  have read'' b : ξ.denote τ b ↔ Il_original_bad_d kp i a' b J := readₛ il_bad_original_sat_l kp (τ.push b) ..
  obtain_dep ⟨b₀,hb,min₂⟩ :=
    il_ordinal_least_l kp sep ξ τ (il_original_ordinals_l kp bad').2.2 ((read'' b').mpr bad')
  exact_pack ⟨i,a',b₀,(read'' b₀).mp hb,fun k ki a b bad => min₀ k ki ((read k).mpr ⟨a,b,bad⟩),
    fun a ha b bad => min₁ a ha ((read' a).mpr ⟨b,bad⟩),fun b hb bad => min₂ b hb ((read'' b).mpr bad)⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际大行箭头一次运输同一最小候选的十个种子坐标，固定四参数采用已选定的像。 -/
theorem il_window_seed_move_l {ω c X R d Y S q : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S) (map : Smap_d I ω c d X Y q)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (a : Fin 4 → (smdl_structure_l I (R := R) src.2.1).Domain)
    (b : Fin 4 → (smdl_structure_l I (R := S) dst.2.1).Domain)
    (graph : ∀ i, Rd_entry_d (a i).val (b i).val q)
    (s : Fin 10 → (smdl_structure_l I (R := R) src.2.1).Domain)
    (seed : Il_window_seed_d kp (a 0) (a 1) (a 2) (a 3) s) :
    ∃ t, Il_window_seed_d (map.native_models_l Z hw src dst kp) (b 0) (b 1) (b 2) (b 3) t ∧
      ∀ i, Rd_entry_d (s i).val (t i).val q := by
  let A := smdl_structure_l I (R := R) src.2.1
  let B := smdl_structure_l I (R := S) dst.2.1
  have point i : ∃ y : B.Domain, Rd_entry_d (s i).val y.val q := by
    obtain_dep ⟨y,hy,sy⟩ := map.1.1.2.2 (s i).val (s i).property
    exact ⟨⟨y,hy⟩,sy⟩
  obtain_dep ⟨t,tp⟩ := Classical.axiomOfChoice point
  let ρ : Env A 14 := ⟨fun i => Fin.addCases (m := 4) (n := 10) (motive := fun _ => A.Domain) a s i,fun _ => a 0⟩
  let σ : Env B 14 := ⟨fun i => Fin.addCases (m := 4) (n := 10) (motive := fun _ => B.Domain) b t i,fun _ => b 0⟩
  let u (i : Fin 4) : Term 14 := .bound (i.castAdd 10)
  let v (i : Fin 10) : Term 14 := .bound (i.natAdd 4)
  let φ := il_window_seed_m (u 0) (u 1) (u 2) (u 3) v
  have closed : φ.FreeClosed := il_window_seed_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl (fun _ => rfl)
  have left : Formula.satisfies ρ φ ↔ Il_window_seed_d kp (a 0) (a 1) (a 2) (a 3) s := by
    simpa only [φ,ρ,u,v,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right] using
      il_window_seed_sat_l kp ρ (u 0) (u 1) (u 2) (u 3) v
  have right : Formula.satisfies σ φ ↔ Il_window_seed_d (map.native_models_l Z hw src dst kp) (b 0) (b 1) (b 2) (b 3) t := by
    simpa only [φ,σ,u,v,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right] using
      il_window_seed_sat_l (map.native_models_l Z hw src dst kp) σ (u 0) (u 1) (u 2) (u 3) v
  have move (i : Fin 14) : Rd_entry_d (ρ.bound i).val (σ.bound i).val q := Fin.addCases
    (m := 4) (n := 10) (motive := fun j => Rd_entry_d (ρ.bound j).val (σ.bound j).val q)
    (fun i => by simpa only [ρ,σ,Fin.addCases_left] using graph i)
    (fun i => by simpa only [ρ,σ,Fin.addCases_right] using tp i) i
  exact ⟨t,right.mp ((smap_source_l I Z hw src dst map φ closed ρ σ move).mp (left.mpr seed)),tp⟩

/-- 同一句最小性沿原关系初等图搬到较早行，同时保持原理想和三个坐标。 -/
theorem il_min_original_image_l {ω c X R d Y S q : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S) (map : Smap_d I ω c d X Y q)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (a : Fin 4 → (smdl_structure_l I (R := R) src.2.1).Domain)
    (b : Fin 4 → (smdl_structure_l I (R := S) dst.2.1).Domain)
    (graph : ∀ i, Rd_entry_d (a i).val (b i).val q)
    (min : Il_min_original_d kp (a 0) (a 1) (a 2) (a 3)) :
    Il_min_original_d (map.native_models_l Z hw src dst kp) (b 0) (b 1) (b 2) (b 3) := by
  let ρ : Env (smdl_structure_l I (R := R) src.2.1) 4 := ⟨a,fun _ => a 0⟩
  let η : Env (smdl_structure_l I (R := S) dst.2.1) 4 := ⟨b,fun _ => b 0⟩
  let φ := il_min_original_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have move := smap_source_l I Z hw src dst map φ (il_min_original_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ η graph
  exact (il_min_original_sat_l (map.native_models_l Z hw src dst kp) η ..).mp
    (move.mp ((il_min_original_sat_l kp ρ ..).mpr min))

/-- 母背景改变时，原生集合行的成员同构保持同一个四参数最小公式。 -/
theorem il_min_original_iso_l {B : Structure.{v}} (ka : M.Models KP) (kb : B.Models KP)
    (f : M.Domain → B.Domain) (onto : Function.Surjective f) (mem : ∀ x y, M.mem x y ↔ B.mem (f x) (f y))
    (a : Fin 4 → M.Domain) (min : Il_min_original_d ka (a 0) (a 1) (a 2) (a 3)) :
    Il_min_original_d kb (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3)) := by
  let α : Env M 4 := ⟨a,fun _ => a 0⟩
  exact (il_min_original_sat_l kb (image_env_l f α) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((formula_image_l f onto mem _ α).mp ((il_min_original_sat_l ka α (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr min))

/-- 原生集合行的成员同构逐槽搬运规范种子，保留共同预算。 -/
theorem il_window_seed_iso_l {B : Structure.{v}} (ka : M.Models KP) (kb : B.Models KP)
    (f : M.Domain → B.Domain) (onto : Function.Surjective f) (mem : ∀ x y, M.mem x y ↔ B.mem (f x) (f y))
    (a : Fin 4 → M.Domain) (s : Fin 10 → M.Domain) (seed : Il_window_seed_d ka (a 0) (a 1) (a 2) (a 3) s) :
    Il_window_seed_d kb (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3)) (fun i => f (s i)) := by
  let ρ : Env M 14 := ⟨fun i => Fin.addCases (m := 4) (n := 10) (motive := fun _ => M.Domain) a s i,fun _ => a 0⟩
  let u (i : Fin 4) : Term 14 := .bound (i.castAdd 10)
  let t (i : Fin 10) : Term 14 := .bound (i.natAdd 4)
  have old : Formula.satisfies ρ (il_window_seed_m (u 0) (u 1) (u 2) (u 3) t) := by
    apply (il_window_seed_sat_l ka ρ (u 0) (u 1) (u 2) (u 3) t).mpr
    simpa only [ρ,u,t,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right] using seed
  have move := (il_window_seed_sat_l kb (image_env_l f ρ) (u 0) (u 1) (u 2) (u 3) t).mp
    ((formula_image_l f onto mem _ ρ).mp old)
  simpa only [ρ,u,t,Definitional.Term.eval,image_env_l,Fin.addCases_left,Fin.addCases_right] using move

end YesMetaZFC.SetTheory.Pmax

/-! ## 同一较早大行中的严格缩尾反证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {L N : Structure.{u}}

/-- 原尾史在实际辅助扩张中取得可数性，其坏档案给出地面 B。
    同一第二坐标下，第一坐标缩短或第三坐标严格下降都排斥已运输的最小性。 -/
theorem il_min_original_tail_false_l (kp : L.Models KP) (zc : N.Models ZFC)
    (sep : Sep_schema_d L) (power : ∀ A, ∃ P, L.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, L.IsOrdinal ν ∧ L.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      L.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : WellFounded L.mem) (wn : WellFounded N.mem) (j : L.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, L.mem y a ∧ j y = x)
    {γ χ η J δ ζ : L.Domain} (min : Il_min_original_d kp γ χ η J)
    (short : δ = γ ∨ L.mem δ γ) (low : L.mem ζ η)
    {s : Fin 10 → L.Domain} (seed : Il_window_seed_d kp δ χ ζ J s)
    (src : Smem_d (kp_pair_l kp) (s 9) (s 7) (s 8))
    (v : Fin 8 → L.Domain) (frame : Il_ground_frame_d 0 (il_window_args_m δ ζ J s) v)
    {G : N.Domain → Prop} (g : Generic_d N (j (v 6)) (j (v 7)) (j (v 6)) G) :
    let Z := ZFC.models_zf_l zc
    let kn := ZF.modelsKP Z
    let I := kp_pair_l kn
    let root := image_smem_l j ji jf kp kn src
    (smdl_structure_l I (R := j (s 8)) root.1.2.1).Models KP →
    Sc_theory_d I (j (s 0)) (j (s 7)) (j (s 8)) → Sc_uniform_d I (j (s 0)) (j (s 7)) (j (s 8)) (j (s 5)) →
    Il_bad_window_d Z (j (s 0)) (j (s 3)) (j (s 4)) (j (s 5)) (j J) (j δ) (j ζ) (j (s 9)) → False := by
  dsimp only
  intro kH th un bad
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,recover⟩ :=
    il_aux_original_bad_l kp zc sep power enum wf wn j ji jf seed src kH th un v frame g
  have hb := recover bad
  rcases short with rfl | short
  · exact min.2.2.2 ζ low hb
  · exact min.2.1 δ short χ ζ hb

end YesMetaZFC.SetTheory.Pmax
