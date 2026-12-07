import YesMetaZFC.Model.SetTheory.Relations.NumericProgram
import YesMetaZFC.SetTheory.Descriptive.Analytic.FiniteQueryImage

/-! # 实际数字程序在两侧使用相同公式和查询位置 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem nr_list_arg_image_l (j : M.Domain → N.Domain)
    (l : List M.Domain) (i : Fin l.length) :
    j (l.get i) = (l.map j).get (i.cast (List.length_map ..).symm) := by
  exact (List.getElem_map j).symm

theorem Nr_tpl.rule_image_l (j : M.Domain → N.Domain) {n m r}
    (g : Nr_tpl n m r) (A k : M.Domain) (a : Fin m → M.Domain) :
    (g.rule_m A k a).image_m j = g.rule_m (j A) (j k) (j ∘ a) := by
  have args : j ∘ (Fin.cases A (Fin.cases k a)) =
      Fin.cases (j A) (Fin.cases (j k) (j ∘ a)) :=
    funext fun i => Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  simp only [Nr_tpl.rule_m,Af_rule.image_m,args]

private theorem nr_gate_image_l (j : M.Domain → N.Domain) {m} (A k one : M.Domain)
    (tags : Fin 3 → M.Domain) (a : Fin m → M.Domain)
    (g : Nr_gate) (φ : Formula 1 (3+m)) (hc : φ.FreeClosed) (hd : φ.IsDelta0) :
    (nr_gate_rule_m A k one tags a g φ hc hd).image_m j =
      nr_gate_rule_m (j A) (j k) (j one) (j ∘ tags) (j ∘ a) g φ hc hd := by
  simp only [nr_gate_rule_m,Nr_tpl.rule_image_l]
  congr 1
  funext i
  refine Fin.addCases (motive := fun i =>
    j (Fin.addCases (Fin.lastCases one tags) a i) =
      Fin.addCases (Fin.lastCases (j one) (j ∘ tags)) (j ∘ a) i) ?_ ?_ i
  · intro i
    simp only [Fin.addCases_left]
    refine Fin.lastCases (motive := fun i => j (Fin.lastCases one tags i) =
      Fin.lastCases (j one) (j ∘ tags) i) ?_ ?_ i
    · simp only [Fin.lastCases_last]
    · intro i
      simp only [Fin.lastCases_castSucc,Function.comp_apply]
  · intro i
    simp only [Fin.addCases_right,Function.comp_apply]

private theorem nr_same_image_l (j : M.Domain → N.Domain) (A k one X : M.Domain)
    (tags : Fin 3 → M.Domain) (g : Nr_gate) :
    (nr_same_rule_m A k one X tags g).image_m j =
      nr_same_rule_m (j A) (j k) (j one) (j X) (j ∘ tags) g := by
  exact nr_gate_image_l j A k one tags (fun _ => X) g _ _ _

private theorem nr_atom_image_l (j : M.Domain → N.Domain) (ω A k one X t s : M.Domain)
    {n} (b : Nr_atom n) :
    (nr_atom_rule_m ω A k one X t s b).image_m j =
      nr_atom_rule_m (j ω) (j A) (j k) (j one) (j X) (j t) (j s) b := by
  simp only [nr_atom_rule_m,nr_gate_image_l]
  congr 1
  · funext i
    exact nr_list_arg_image_l j [t,s,s] i
  · funext i
    exact nr_list_arg_image_l j [ω,X] i

private theorem nr_exists_image_l (j : M.Domain → N.Domain) (ω A X Y k t w s one : M.Domain) :
    (nr_exists_rule_m ω A X Y k t w s one).image_m j =
      nr_exists_rule_m (j ω) (j A) (j X) (j Y) (j k) (j t) (j w) (j s) (j one) := by
  have args : j ∘ (fun i : Fin 9 => [ω,A,X,Y,k,t,w,s,one].get i) =
      fun i => [j ω,j A,j X,j Y,j k,j t,j w,j s,j one].get i :=
    funext fun i => nr_list_arg_image_l j [ω,A,X,Y,k,t,w,s,one] i
  simp only [Af_rule.image_m,nr_exists_rule_m,args]
  rfl

noncomputable def Nr_trace.image_m (j : M.Domain → N.Domain) :
    {n : Nat} → (φ : Nr_formula n) → Nr_trace M φ → Nr_trace N φ
  | _, .bot, _ | _, .dom _, _ | _, .edge _ _, _ => PUnit.unit
  | _, .neg φ, c => (j c.1,Nr_trace.image_m j φ c.2)
  | _, .bin _ φ ψ, c => ((j c.1.1,Nr_trace.image_m j φ c.1.2),(j c.2.1,Nr_trace.image_m j ψ c.2.2))
  | _, .ex φ, c => ((j c.1.1,Nr_trace.image_m j φ c.1.2),j c.2)

theorem Nr_trace.tags_image_l (j : M.Domain → N.Domain) {n} (φ : Nr_formula n)
    (t : M.Domain) (c : Nr_trace M φ) :
    (nr_tags_l M φ t c).map j = nr_tags_l N φ (j t) (Nr_trace.image_m j φ c) := by
  induction φ generalizing t with
  | bot | dom | edge => rfl
  | neg φ ih =>
    obtain_dep ⟨s,c⟩ := c
    simp only [nr_tags_l,Nr_trace.image_m,List.map_cons,ih]
  | bin _ φ ψ ih jh =>
    obtain_dep ⟨⟨s,c⟩,q,l⟩ := c
    simp only [nr_tags_l,Nr_trace.image_m,List.map_cons,List.map_append,ih,jh]
  | ex φ ih =>
    obtain_dep ⟨⟨s,c⟩,w⟩ := c
    simp only [nr_tags_l,Nr_trace.image_m,List.map_cons,ih]

theorem nr_program_image_l (j : M.Domain → N.Domain) (ω A k one dt rt : M.Domain)
    (X : Nat → M.Domain) {n} (φ : Nr_formula n) (t : M.Domain) (c : Nr_trace M φ) :
    (nr_program_m ω A k one dt rt X φ t c).map (Af_rule.image_m j) =
      nr_program_m (j ω) (j A) (j k) (j one) (j dt) (j rt) (j ∘ X) φ (j t) (Nr_trace.image_m j φ c) := by
  induction φ generalizing t with
  | bot => simp only [nr_program_m,List.map_cons,List.map_nil,nr_same_image_l]; rfl
  | dom | edge => simp only [nr_program_m,List.map_cons,List.map_nil,nr_atom_image_l]; rfl
  | neg φ ih =>
    obtain_dep ⟨s,c⟩ := c
    simp only [nr_program_m,Nr_trace.image_m,List.map_cons,nr_same_image_l,ih]
    congr 2
    exact funext fun i => nr_list_arg_image_l j [t,s,s] i
  | bin _ φ ψ ih jh =>
    obtain_dep ⟨⟨s,c⟩,q,l⟩ := c
    simp only [nr_program_m,Nr_trace.image_m,List.map_cons,List.map_append,nr_same_image_l,ih,jh]
    congr 2
    exact funext fun i => nr_list_arg_image_l j [t,s,q] i
  | ex φ ih =>
    obtain_dep ⟨⟨s,c⟩,w⟩ := c
    simp only [nr_program_m,Nr_trace.image_m,List.map_cons,nr_exists_image_l,ih,Function.comp_apply]

end YesMetaZFC.SetTheory.Internal
