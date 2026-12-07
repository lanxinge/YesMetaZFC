import YesMetaZFC.Model.SetTheory.Relations.NumericFormulaNode
import YesMetaZFC.Model.SetTheory.Relations.NumericCertificate

/-! # 整个数字公式的一份有限局部规则 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Nr_formula.height_l : {n : Nat} → Nr_formula n → Nat
  | _, .bot | _, .dom _ | _, .edge _ _ => 0
  | _, .neg φ => φ.height_l
  | _, .bin _ φ ψ => max φ.height_l ψ.height_l
  | _, .ex φ => φ.height_l + 1

noncomputable def nr_tags_l (M : Structure.{u}) : {n : Nat} → (φ : Nr_formula n) → M.Domain → Nr_trace M φ → List M.Domain
  | _, .bot, t, _ | _, .dom _, t, _ | _, .edge _ _, t, _ => [t]
  | _, .neg φ, t, c => t :: nr_tags_l M φ c.1 c.2
  | _, .bin _ φ ψ, t, c => t :: (nr_tags_l M φ c.1.1 c.1.2 ++ nr_tags_l M ψ c.2.1 c.2.2)
  | _, .ex φ, t, c => t :: c.2 :: nr_tags_l M φ c.1.1 c.1.2

theorem Nr_trace.root_tag_l {n} (φ : Nr_formula n) (t : M.Domain) (c : Nr_trace M φ) :
    t ∈ nr_tags_l M φ t c := by
  cases φ <;> exact .head _

/-- 递归展开固定数字程序。每种节点都生成可在共同词空间上分离的实际规则。 -/
noncomputable def nr_program_m (ω A k one dt rt : M.Domain) (X : Nat → M.Domain) :
    {n : Nat} → (φ : Nr_formula n) → M.Domain → Nr_trace M φ → List (Af_rule M)
  | n, .bot, t, _ => [nr_same_rule_m A k one (X n) (fun _ => t) .bot]
  | n, .dom i, t, _ => [nr_atom_rule_m ω A k one (X n) t dt (.dom i)]
  | n, .edge i j, t, _ => [nr_atom_rule_m ω A k one (X n) t rt (.edge i j)]
  | n, .neg φ, t, (s,c) => nr_same_rule_m A k one (X n) (fun i => [t,s,s].get i) .neg ::
      nr_program_m ω A k one dt rt X φ s c
  | n, .bin b φ ψ, t, ((s,c),(v,e)) =>
      nr_same_rule_m A k one (X n) (fun i => [t,s,v].get i) (.bin b) ::
        (nr_program_m ω A k one dt rt X φ s c ++ nr_program_m ω A k one dt rt X ψ v e)
  | n, .ex φ, t, ((s,c),w) => nr_exists_rule_m ω A (X n) (X (n+1)) k t w s one ::
      nr_program_m ω A k one dt rt X φ s c

noncomputable abbrev Nr_edge_bit_d (A k f rt one x y : M.Domain) : Prop :=
  ∃ p, KPair_d M p x y ∧ Nr_tag_value_d A k f rt p one

noncomputable abbrev Nr_program_eval_d {n} (ω A k f one dt rt : M.Domain) (φ : Nr_formula n) (e : Rt_env ω n) : Prop :=
  φ.denote (fun x => M.mem x ω) (fun x => Nr_tag_value_d A k f dt x one)
    (Nr_edge_bit_d A k f rt one) (fun i => (e i.castSucc).val)

/-- 用同一份实数的原子列解释公式，任何通过全部局部规则的表都给出正确根真值。 -/
theorem nr_program_read_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k f one dt rt : M.Domain} {X Y : Nat → M.Domain}
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k) (ωA : M.MemberSubset ω A)
    (ff : Fn0_d ω ω f) (grid : Nr_grid_d ω X Y) {d : Nat} (hd : 1 ≤ d)
    (rows : ∀ n, n ≤ d → M.MemberSubset (X n) A)
    (keys : ∀ n, n ≤ d → ∀ t p r, M.mem t ω → M.mem p (X n) → KPair_d M r t p → M.mem r A)
    (dtw : M.mem dt ω) (rtw : M.mem rt ω)
    {n} (φ : Nr_formula n) (t : M.Domain) (c : Nr_trace M φ)
    (height : n + φ.height_l ≤ d) (tw : ∀ s ∈ nr_tags_l M φ t c, M.mem s ω)
    (pass : ∀ r ∈ nr_program_m ω A k one dt rt X φ t c, ¬ r.reject_d f)
    (e : Rt_env ω n) {p : M.Domain} (ep : Rt_tuple_d (fun i => (e i).val) p) :
    Nr_tag_value_d A k f t p one ↔ Nr_program_eval_d ω A k f one dt rt φ e := by
  induction φ generalizing p t with
  | @bot n =>
    have pX := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    exact ((nr_same_rule_l ext pair ew ref ωA (rows n h) ff (fun _ => t) .bot
      (fun _ _ _ pX c => keys n h _ _ _ (tw t (.head _)) pX c)).mp
      (pass _ (.head _))) p pX
  | @dom n i =>
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    have atom := (nr_atom_rule_l ext pair ew ref ωA (rows n h) ff (.dom i) (grid.rows_l n)
      (fun _ _ pX c => keys n h _ _ _ (tw t (.head _)) pX c) (fun a q r => ?_)).mp (pass _ (.head _))
    · exact atom e p (e i.castSucc).val ep rfl
    · have eq : q = (a i.castSucc).val := r
      subst q
      exact ⟨ωA _ (a i.castSucc).property,fun r c => keys 0 (Nat.zero_le _) dt _ r dtw
        (grid.start.symm ▸ (a i.castSucc).property) c⟩
  | @edge n i j =>
    have h : n ≤ d := by simpa only [Nr_formula.height_l,Nat.add_zero] using height
    have atom := (nr_atom_rule_l ext pair ew ref ωA (rows n h) ff (.edge i j) (grid.rows_l n)
      (fun _ _ pX c => keys n h _ _ _ (tw t (.head _)) pX c) (fun a q c => ?_)).mp (pass _ (.head _))
    · constructor
      · intro yes
        obtain_dep ⟨q,k⟩ := pair (e i.castSucc).val (e j.castSucc).val
        exact ⟨q,k,(atom e p q ep k).mp yes⟩
      · rintro ⟨q,k,hq⟩
        exact (atom e p q ep k).mpr hq
    · have qX := (grid.step 0 q).mpr ⟨_,(a i.castSucc).property,_,
        grid.start.symm ▸ (a j.castSucc).property,c⟩
      exact ⟨rows 1 hd q qX,fun r c => keys 1 hd rt q r rtw qX c⟩
  | @neg n φ ih =>
    obtain_dep ⟨s,c⟩ := c
    have h : n ≤ d := by omega
    have pX := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
    have sw := tw s (.tail _ (c.root_tag_l φ s))
    let ts : Fin 3 → M.Domain := fun i => [t,s,s].get i
    have tw' (i : Fin 3) : M.mem (ts i) ω := Fin.cases (tw t (.head _))
      (Fin.cases sw (Fin.cases sw (fun j => Fin.elim0 j))) i
    have chk := (nr_same_rule_l ext pair ew ref ωA (rows n h) ff ts .neg
      (fun i p r pX c => keys n h _ _ _ (tw' i) pX c)).mp (pass _ (.head _))
    exact (chk p pX).trans (not_congr (ih s c height (fun x hx => tw x (.tail _ hx))
      (fun r hr => pass r (.tail _ hr)) e ep))
  | @bin n b φ ψ ih jh =>
    obtain_dep ⟨⟨s,c⟩,⟨v,a⟩⟩ := c
    have hh : n + max φ.height_l ψ.height_l ≤ d := height
    have h₁ := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left φ.height_l ψ.height_l) n) hh
    have h₂ := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right φ.height_l ψ.height_l) n) hh
    have h : n ≤ d := by omega
    have pX := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
    have l x (hx : x ∈ nr_tags_l M φ s c) := tw x (.tail _ (List.mem_append_left _ hx))
    have r x (hx : x ∈ nr_tags_l M ψ v a) := tw x (.tail _ (List.mem_append_right _ hx))
    let ts : Fin 3 → M.Domain := fun i => [t,s,v].get i
    have typed (i : Fin 3) : M.mem (ts i) ω := Fin.cases (tw t (.head _))
      (Fin.cases (l s (c.root_tag_l φ s)) (Fin.cases (r v (a.root_tag_l ψ v)) (fun j => Fin.elim0 j))) i
    have chk := (nr_same_rule_l ext pair ew ref ωA (rows n h) ff ts (.bin b)
      (fun i p r pX c => keys n h _ _ _ (typed i) pX c)).mp (pass _ (.head _))
    refine (chk p pX).trans ?_
    have left := ih s c h₁ l (fun r hr => pass r (.tail _ (List.mem_append_left _ hr))) e ep
    have right := jh v a h₂ r (fun r hr => pass r (.tail _ (List.mem_append_right _ hr))) e ep
    cases b
    · exact and_congr left right
    · exact or_congr left right
    · exact imp_congr left right
    · exact iff_congr left right
  | @ex n φ ih =>
    obtain_dep ⟨⟨s,c⟩,w⟩ := c
    have hh : n + (φ.height_l+1) ≤ d := height
    have h : n ≤ d := by omega
    have h' : n+1 ≤ d := by omega
    have hφ : n+1+φ.height_l ≤ d := by omega
    have pX := (grid.rows_l n p).mpr ⟨e,ep,trivial⟩
    have wt := tw w (.tail _ (.head _))
    have st := tw s (.tail _ (.tail _ (c.root_tag_l φ s)))
    have chk := (nr_exists_rule_l ext pair ew ref ωA (rows n h) (rows (n+1) h')
      (fun p r hp c => keys n h t p r (tw t (.head _)) hp c)
      (fun p r hp c => keys n h w p r wt hp c)
      (fun p r hp c => keys (n+1) h' s p r st hp c) ff).mp (pass _ (.head _))
    have child (x : {x : M.Domain // M.mem x ω}) {q} (c' : KPair_d M q x.val p) :
        Nr_tag_value_d A k f s q one ↔ Nr_program_eval_d ω A k f one dt rt φ (Fin.cases x e) := by
      let a : Rt_env ω (n+1) := Fin.cases x e
      have ap : Rt_tuple_d (fun i => (a i).val) q := ⟨p,c',ep⟩
      exact ih s c hφ (fun y hy => tw y (.tail _ (.tail _ hy))) (fun r hr => pass r (.tail _ hr)) a ap
    refine Iff.trans ?_ (nr_eval_ex_l ω _ _ φ e).symm
    constructor
    · intro pt
      obtain_dep ⟨x,ix,hx,xw⟩ := nr_tag_value_exists_l pair ew ref ff (fun r c => keys n h w p r wt pX c)
      have xω := (ff.bound_l xw).2
      obtain_dep ⟨q,j⟩ := pair x p
      have qX := (grid.step n q).mpr ⟨x,xω,p,pX,j⟩
      exact ⟨⟨x,xω⟩,(child ⟨x,xω⟩ j).mp ((chk p pX x xω q qX j).2 pt ⟨ix,hx,xw⟩)⟩
    · rintro ⟨x,hx⟩
      obtain_dep ⟨q,j⟩ := pair x.val p
      have qX := (grid.step n q).mpr ⟨x.val,x.property,p,pX,j⟩
      exact (chk p pX x.val x.property q qX j).1 ((child x j).mpr hx)

end YesMetaZFC.SetTheory.Internal
