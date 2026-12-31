import YesMetaZFC.Model.SetTheory.Multiverse.ColumnModel
import YesMetaZFC.Model.SetTheory.Multiverse.ColumnProduct
import YesMetaZFC.Model.SetTheory.Multiverse.SupportProjection
import YesMetaZFC.Model.SetTheory.Multiverse.WindowTransfer

/-! # 同一模型中同时实现任意指定的理想族

每个对象可用所有坐标族，但对每一族都只能使用一个该理想允许的支撑。
各族可以互作参数。向上用指标投影保留完整窗口，向下用带参数的
第三列检验排除额外消息。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
open Definitional.Project Internal InnerModel
universe u

variable {T : Type} {J : T → (Nat → Prop) → Prop}
  (js : ∀ t, SupportIdeal_l (J t))

def family_l (js : ∀ t, SupportIdeal_l (J t)) : SupportSystem_l (T → Index) where
  Level := ∀ t, {A // J t A}
  inhabited := ⟨fun t => ⟨_,(js t).empty_l⟩⟩
  rel B x y := ∀ t, (x t).1 = (y t).1 ∧ Agree_l (B t).val (x t).2 (y t).2
  join B C := by
    refine ⟨fun t => ⟨_,(js t).join (B t).property (C t).property⟩,fun x y h => ⟨?_,?_⟩⟩
    · exact fun t => ⟨(h t).1,fun i => ⟨((h t).2 i).1,fun v => ((h t).2 i).2 (Or.inl v)⟩⟩
    · exact fun t => ⟨(h t).1,fun i => ⟨((h t).2 i).1,fun v => ((h t).2 i).2 (Or.inr v)⟩⟩

theoremₛ family_support_l {α : Type u} (t : T) {f : Index → α}
    (h : (limits_l (js t)).Respects_l f) :
    (family_l js).Respects_l (fun x => f (x t)) := by
  classical
  obtain ⟨A,j,p⟩ := (supported_l (js t)).mp h
  let B (s : T) := if s = t then A else fun _ => False
  have small s : J s (B s) := by
    by_cases e : s = t
    · subst s
      simpa [B] using j
    · simpa [B,e] using (js s).empty_l
  refine ⟨fun s => ⟨B s,small s⟩,fun x y a => ?_⟩
  have eq := (a t).1
  have agree : Agree_l A (x t).2 (y t).2 := by
    have r : Agree_l (B t) (x t).2 (y t).2 := (a t).2
    simpa only [B,ite_true] using r
  exact (p _ _ _ agree).trans (congrArg f (Prod.ext eq rfl))

variable (M : Structure.{u}) (D : Filter (T → Index))

noncomputable abbrev joint_l := (family_l js).world_l M D
noncomputable abbrev base_l := (family_l js).diag_l M D

variable {M} (p : Nat → M.Domain)

noncomputable def series_l (t : T) (a : Nat → Nat) (i : Nat) : (joint_l js M D).Domain :=
  (family_l js).point_l M D (family_support_l js t (access_l (js t) p a i))

variable {D} {U : Filter Nat} (u : U.IsUltrafilter) (tail : ∀ k, U.sets (fun n => k ≤ n))
  (v : D.IsUltrafilter) (laws : ∀ t, Marginal_l U D t)
  (Z : M.Models ZF) {ω : M.Domain} (w : M.IsOmega ω)

include u v laws Z in
theoremₛ place_l (t : T) :
    ∃ e : (universe_l (js t) M U).Domain → (joint_l js M D).Domain,
      Pe_d e ∧ (∀ x, e (embed_l (js t) M U x) = base_l js M D x) ∧
      ∀ a i, e (marks_l (js t) U p a i) = series_l js D p t a i := by
  obtain ⟨e,el,map⟩ := SupportSystem_l.projection_l (M := M) Z.1 (ultra_l u) v
    (fun x => x t) (laws t).law (fun _ h => family_support_l js t h)
  exact ⟨e,el,fun x => map _ _ _,fun a i => map _ _ _⟩

include u v laws Z in
/-- 跨理想比较。旧参数可任取，同一个公式里的标记数只需有限。 -/
theoremₛ joint_type_l (s t : T) (a b : Nat → Nat) :
    SameType_l (base_l js M D) (series_l js D p s a) (series_l js D p t b) := by
  intro n params φ fc
  let σ (z : Nat → Nat) : Env M n := ⟨fun i => Sum.elim id (fun j => p (z j)) (params i),
    fun _ => p (z 0)⟩
  let P z := Formula.satisfies (σ z) φ
  have read k c :
      Formula.satisfies (marked_env_l (base_l js M D) (series_l js D p k c) params) φ ↔
        (measure_l U).sets (fun z => P (view_l c z.2)) := by
    refine Iff.trans ?_ ((laws k).law _)
    apply (family_l js).los_l M v Z.1 φ fc _ (fun x => σ (view_l c (x k).2))
    intro i
    simp only [marked_env_l,σ]
    cases params i <;> rfl
  exact (read s a).trans ((view_iff_l u a b P).trans (read t b).symm)

include laws in
/-- 即使代表依赖其他所有坐标族，在每一指定族中仍只有一个小集可破坏替换。 -/
theoremₛ joint_shadow_l (t : T) (a : Nat → Nat) (X : (joint_l js M D).Domain) :
    ∃ A, J t A ∧ ∀ i, ¬ A i → a i = 1 →
      ((joint_l js M D).mem (series_l js D p t a i) X ↔
       (joint_l js M D).mem (series_l js D p t (alternate_l a i) i) X) := by
  let L := family_l js
  obtain ⟨f,h,rfl⟩ := L.rep_l M D X
  obtain ⟨B,ok⟩ := h
  refine ⟨(B t).val,(B t).property,fun i miss ai => ?_⟩
  have test := (laws t).shadow i (fun x n => M.mem (p n) (f x)) (by
    intro x n y z ag m
    have eq : f (put_l x t (n,y)) = f (put_l x t (n,z)) := by
      apply ok
      intro s
      by_cases ts : s = t
      · subst s
        simp only [here_l]
        exact ⟨trivial,fun j => ⟨(ag j).1,fun k => (ag j).2 (fun e => miss (e ▸ k))⟩⟩
      · simp only [away_l _ ts]
        exact ⟨trivial,fun _ => ⟨rfl,fun _ => rfl⟩⟩
    rw [eq])
  have hf : L.Respects_l f := ⟨B,ok⟩
  refine (L.member_l M D _ hf).trans (Iff.trans ?_ (L.member_l M D _ hf).symm)
  simpa only [view_l,ai,alternate_l,ite_true] using test

variable {p} (inc : Increasing_l M ω p)

include Z u tail v laws inc in
theoremₛ joint_rising_l (t : T) (a : Nat → Nat) :
    Increasing_l (joint_l js M D) (base_l js M D ω) (series_l js D p t a) := by
  obtain ⟨e,el,base,col⟩ := place_l js p u v laws Z t
  have ans := (rising_l (js t) u tail inc a).map_l el
  simpa only [base,col] using ans

include Z u tail v laws w inc in
theoremₛ joint_read_l (t : T) (S : Nat → Prop) (A : (joint_l js M D).Domain) (r : Nat → Prop) :
    CanRead_l (joint_l js M D) (series_l js D p t (select_l S)) A r ↔
      J t (fun i => r i ∧ ¬ S i) := by
  let N := joint_l js M D
  let a := select_l S
  let h := series_l js D p t a
  have z := (family_l js).models_l M v Z
  have wn := (family_l js).diagonal_omega_l M v Z.1 w
  have rise := joint_rising_l js u tail v laws Z inc t a
  obtain ⟨e,el,_,col⟩ := place_l js p u v laws Z t
  constructor
  · intro read
    obtain ⟨X,_,m⟩ := (can_read_mask_l z wn rise A r).mp read
    obtain ⟨B,b,sw⟩ := joint_shadow_l js p laws t a X
    apply (js t).lower _ b
    rintro i ⟨ri,out⟩
    apply Classical.byContradiction
    intro miss
    have ai : a i = 1 := by simp [a,select_l,out]
    have hit : N.mem (h i) X :=
      (m (i+1) _ (rise.2 _ _ (Nat.lt_succ_self i))).mpr ⟨i,Nat.lt_succ_self _,ri,rfl⟩
    let g := series_l js D p t (alternate_l a i)
    have lo : N.mem (h i) (g i) := by
      have l := (mem_map_l el).mp (spare_gt_l (js t) tail inc a ai)
      simpa only [col] using l
    have hi : N.mem (g i) (h (i+1)) := by
      have l := (rising_l (js t) u tail inc (alternate_l a i)).2 i _ (Nat.lt_succ_self i)
      rw [unchanged_l (js t) a (Nat.succ_ne_self i)] at l
      simpa only [col] using (mem_map_l el).mp l
    exact m.gap_l z wn rise lo hi ((sw i miss ai).mp hit)
  · intro small
    have old := (read_iff_l (js t) u tail inc Z w S (embed_l (js t) M U ω) r).mpr small
    have new := old.map_l ((limits_l (js t)).models_l M (ultra_l u) Z) z.1 el
    simp only [row_l,col] at new
    exact new.translate_l z wn rise A

include Z u v laws in
theoremₛ joint_interval_l {d H} (p : Nat → M.Domain) (inside : ∀ i, M.mem d (p i) ∧ M.mem (p i) H)
    (t : T) (a : Nat → Nat) (k : Nat) :
    (joint_l js M D).mem (base_l js M D d) (series_l js D p t a k) ∧
      (joint_l js M D).mem (series_l js D p t a k) (base_l js M D H) := by
  obtain ⟨e,el,base,col⟩ := place_l js p u v laws Z t
  obtain ⟨l,r⟩ := interval_l (js t) (U := U) a inside k
  simpa only [base,col] using And.intro ((mem_map_l el).mp l) ((mem_map_l el).mp r)

include Z u tail v laws w inc in
theoremₛ joint_full_l (t : T) : ∀ r, Mv_ssy_d (joint_l js M D) r := by
  have z := (family_l js).models_l M v Z
  have wn := (family_l js).diagonal_omega_l M v Z.1 w
  apply full_system_l z wn (kp_pair_l (ZF.modelsKP z))
    (joint_rising_l js u tail v laws Z inc t (select_l (fun _ => True))) (A := base_l js M D ω)
  exact fun r => (joint_read_l js u tail v laws Z w inc t (fun _ => True) _ r).mpr
    ((js t).lower (fun _ p => p.2 trivial) (js t).empty_l)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace.Columns
