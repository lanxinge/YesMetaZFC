import YesMetaZFC.Logic.Arithmetic.BinaryWord
import YesMetaZFC.Model.Arithmetic.ACA0.Tree
import YesMetaZFC.Model.Arithmetic.PA.StandardWalk

/-! # 标准数域中 WKL 公式与普通有限二叉词的对应

任意指定的数集族都可作为集域。有限分支可以在宿主层给出；
无限路径能否在模型中实现，取决于其方向集是否属于指定的集域。
-/
namespace YesMetaZFC.Model.Arithmetic.ACA0.Tree
open Logic FirstOrder Logic.Arithmetic.BinaryWord
set_option autoImplicit false
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {X // C X}}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC
local_alias "M" => Z2.reduct_m 𝒩

private theorem word_walk_m (E : Nat → Nat → Nat → Prop) (f : Nat → Bool) (n : Nat)
    (h : ∀ i < n, E i (word_l f i) (word_l f (i+1))) :
    PA.Walk.walk_l (ℳ := M) E (1 : Nat) n (word_l f n) := by
  have hPA := PA.Walk.standard_pa_m (C := C) (hC := hC)
  induction n with
  | zero => exact PA.History.zero_m _ _ hPA rfl
  | succ n ih => exact PA.History.step_m _ _ hPA (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem word_edge_m (T : Z2.set_l 𝒩) (f : Nat → Bool) (i : Nat)
    (ht : T.val (word_l f (i+1))) : Edge_d T (word_l f i) (word_l f (i+1)) := by
  refine ⟨ht, ?_⟩
  cases e : f i
  · apply Or.inl
    change word_l f (i+1) = word_l f i + word_l f i
    simp [word_l, e]
  · apply Or.inr
    change word_l f (i+1) = word_l f i + word_l f i + 1
    simp [word_l, e]

theorem omega_inf_m (T : Z2.set_l 𝒩) : Inf_d T (root_l 𝒩) ↔
    ∀ n, ∃ f : Nat → Bool, ∀ k ≤ n, T.val (word_l f k) := by
  have hPA := PA.Walk.standard_pa_m (C := C) (hC := hC)
  constructor
  · intro ht
    have decode (n y : Nat) (h : PA.Walk.walk_l (ℳ := M) (fun _ => Edge_d T) (1 : Nat) n y) :
        ∃ f : Nat → Bool, word_l f n = y ∧ ∀ k ≤ n, T.val (word_l f k) := by
      induction n generalizing y with
      | zero =>
        refine ⟨fun _ => false, (PA.Walk.zero_end_m hPA h).symm, ?_⟩
        rintro k hk
        cases Nat.eq_zero_of_le_zero hk
        exact ht.1
      | succ n ih =>
        obtain ⟨(a : Nat), ha, he⟩ := PA.Walk.last_m (n := n) hPA h
        obtain_dep ⟨f, hf, hT⟩ := ih _ ha
        obtain ⟨b, hb⟩ : ∃ b : Bool, a+a+b.toNat = y := by
          rcases he.2 with e | e
          · exact ⟨false, e.symm⟩
          · exact ⟨true, e.symm⟩
        let g (i : Nat) := if i=n then b else f i
        have same (k : Nat) (hk : k ≤ n) : word_l g k = word_l f k :=
          word_congr_m k (fun i hi => ite_eq_right (show i ≠ n by omega))
        have last : word_l g (n+1) = y := by simpa only [word_l, same n (Nat.le_refl _), g, ite_eq_left rfl, hf] using hb
        refine ⟨g, last, fun k hk => ?_⟩
        rcases Nat.lt_or_eq_of_le hk with lt | rfl
        · rw [same k (by omega)]; exact hT _ (by omega)
        · rw [last]; exact he.1
    intro n
    obtain_dep ⟨y, hy⟩ := ht.2 n
    obtain_dep ⟨f, _, hf⟩ := decode n y hy
    exact ⟨f, hf⟩
  · intro h
    obtain_dep ⟨f, hf⟩ := h 0
    refine ⟨hf 0 (Nat.le_refl _), fun n => ?_⟩
    obtain_dep ⟨g, hg⟩ := h n
    exact ⟨word_l g n, word_walk_m _ g n (fun i hi => word_edge_m T g i (hg (i+1) hi))⟩

theorem omega_path_m (T B : Z2.set_l 𝒩) (f : Nat → Bool) (hf : ∀ i, B.val i ↔ f i = true) :
    Path_d T B ↔ ∀ n, T.val (word_l f n) := by
  have hPA := PA.Walk.standard_pa_m (C := C) (hC := hC)
  constructor
  · intro hp
    have read (n y : Nat) (h : PA.Walk.walk_l (ℳ := M) (BitStep_d T B) (1 : Nat) n y) :
        word_l f n = y ∧ T.val y := by
      induction n generalizing y with
      | zero =>
        have e := PA.Walk.zero_end_m hPA h
        exact ⟨e.symm, e ▸ hp.1⟩
      | succ n ih =>
        obtain ⟨(a : Nat), ha, hd⟩ := PA.Walk.last_m (n := n) hPA h
        obtain_dep ⟨ea, _⟩ := ih _ ha
        refine ⟨?_, hd.1⟩
        rcases hd.2 with ⟨nb, e⟩ | ⟨b, e⟩
        · have hb : f n = false := Bool.eq_false_iff.mpr (fun h => nb ((hf n).mpr h))
          change y = a+a at e
          simpa only [word_l, ea, hb, Bool.toNat_false, Nat.add_zero] using e.symm
        · change y = a+a+1 at e
          simpa only [word_l, ea, (hf n).mp b, Bool.toNat_true] using e.symm
    intro n
    obtain_dep ⟨y, hy⟩ := hp.2 n
    obtain ⟨rfl, ht⟩ := read n y hy
    exact ht
  · intro h
    refine ⟨h 0, fun n => ⟨word_l f n, word_walk_m _ f n (fun i _ => ?_)⟩⟩
    refine ⟨h (i+1), ?_⟩
    cases hb : f i with
    | false => exact Or.inl ⟨fun b => by simpa [hb] using (hf i).mp b,
        by simp only [word_l, hb, Bool.toNat_false, Nat.add_zero]; rfl⟩
    | true => exact Or.inr ⟨(hf i).mpr hb, by simp only [word_l, hb, Bool.toNat_true]; rfl⟩

end YesMetaZFC.Model.Arithmetic.ACA0.Tree
