import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateBounded
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateForall
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateHolds
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateOld

/-! # 实际小泛型扩张中的整族模板语义 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 同一个小泛型扩张同时交付原参数集合、检验集及全部实参数模板的真值。
    每个模板在两侧使用同一对树，且仍由原可数池的同一提升解释。 -/
theorem co_family_template_image_l {ω Ω Λ A W τ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    {B R Y W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μβ : M.mem μ d.β) (vp : M.IsCartesianProduct I Y ω B) (wp : M.IsPowerSetOf W' Y)
    (wsize : M.CardinalLessOrEqual I W' μ) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ C A' E' U', Baire_d J (e ω) C ∧ E.MemberSubset A' C ∧ E.MemberSubset E' C ∧
      Rq_complete_pool_d (e ω) (e d.P) (e d.β) U' ∧ E.CardinalLessOrEqual J U' (e ω) ∧
      (∀ T, E.mem T (e d.W) → Tree_d (e d.F) T ∧ ∀ x,
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) T x →
          Td_measured_projection_d (e ω) (e d.P) (e d.Q) T U' x) ∧
      (∀ x, (E.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
        (E.mem x E' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Te) x)) ∧
      (∀ x, Fn0_d (e ω) (e ω) x → (E.mem x A' ↔ ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tneg) x)) ∧
      (∀ x, E.mem (e x) A' ↔ M.mem x A) ∧ (∀ x, E.mem (e x) E' ↔ M.mem x d.E) ∧
      ∀ n (φ : Rt_form_m n), ∃ T S, M.mem T d.W ∧ M.mem S d.W ∧ Kq_template_d I ω A d.B d.Q d.F T φ ∧
        Kq_template_d J (e ω) A' C (e d.Q) (e d.F) (e T) φ ∧
        ∀ x, Fn0_d (e ω) (e ω) x → (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) x ↔
          ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S) x) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  obtain ⟨C,A',E',U',ba,aC,eC,pool,count,trees,base,aneg,old,oldE,lift⟩ :=
    co_family_projection_image_l CM d hw oβ pow size τβ O gen e gb ei ef ec μβ vp wp wsize
  let grd {n : Nat} (φ : Rt_form_m n) (T : M.Domain) := Kq_template_d I ω A d.B d.Q d.F T φ
  let opp (T S : M.Domain) := ∀ x, Fn0_d ω ω x →
    (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x)
  let value {n : Nat} (T : M.Domain) (v : Fin n → E.Domain) := Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v
  have gc {n} {T S : M.Domain} (c : opp T S) (v : Fin n → M.Domain) (vB : ∀ i, M.mem (v i) d.B) :=
    kq_value_complement_l Z d.baire v vB c
  have xc {n} {T S : M.Domain} (tW : M.mem T d.W) (sW : M.mem S d.W) (c : opp T S)
      (v : Fin n → E.Domain) (vC : ∀ i, E.mem (v i) C) :=
    kq_value_complement_l ZE ba v vC (lift T S tW sW c)
  have correct {n : Nat} (φ : Rt_form_m n) :
      ∀ T S, M.mem T d.W → M.mem S d.W → grd φ T → opp T S →
        ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) → (value T v ↔ Rt_truth_d A' C φ v) := by
    induction φ with
    | falsum =>
      intro T S t s r c v hv
      exact iff_of_false (co_family_template_false_l CM ZE e ei ef d hw ba t r v hv) id
    | @equal n i j =>
      intro T S t s r c v hv
      let f : Formula 1 n := Formula.extensionalEq (.bound i) (.bound j)
      have fclosed : f.FreeClosed := Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))
      have fdelta : f.IsDelta0 := .atom ..
      have ground w : Rt_truth_d A d.B (.equal i j) w ↔ Formula.satisfies ⟨w,fun _ => A⟩ f :=
        (Formula.satisfies_extensionalEq_iff_eq Z.1 (⟨w,fun _ => A⟩ : Env M n) (.bound i) (.bound j)).symm
      exact (co_family_template_delta_l CM ZE e ei ef d hw ba t s r c (lift T S t s c) f fclosed fdelta
        ground A' v hv).trans
        (Formula.satisfies_extensionalEq_iff_eq ZE.1 (⟨v,fun _ => A'⟩ : Env E n) (.bound i) (.bound j))
    | member i j =>
      intro T S t s r c v hv
      exact co_family_template_member_l CM ZE e ei ef d hw ba t r v hv
    | holds i =>
      intro T S t s r c v hv
      exact co_family_template_holds_l CM ZE e ei ef d hw ba t s r c (lift T S t s c)
        (fun x => (base x).1) aneg v hv
    | bounded f fc fd =>
      intro T S t s r c v hv
      exact co_family_template_delta_l CM ZE e ei ef d hw ba t s r c (lift T S t s c) f fc fd
        (fun _ => Iff.rfl) A' v hv
    | @neg n φ ih =>
      intro T S t s r c v hv
      obtain ⟨U,V,u,w,h,r'⟩ := d.templates n φ
      refine (co_family_template_neg_l CM ZE e ei ef d hw ba t s u w (gc c) (gc h) (xc t s c) (xc u w h)
        (fun v h => (r.value_l CM v h).trans (not_congr (r'.value_l CM v h).symm)) v hv).trans ?_
      exact not_congr (ih U V u w r' h v hv)
    | @conj n φ ψ ih jh =>
      intro T S t s r c v hv
      obtain ⟨T₁,S₁,t₁,s₁,c₁,r₁⟩ := d.templates n φ
      obtain ⟨T₂,S₂,t₂,s₂,c₂,r₂⟩ := d.templates n ψ
      let ts : Fin 3 → M.Domain := fun i => [T,T₁,T₂].get i
      let ss : Fin 3 → M.Domain := fun i => [S,S₁,S₂].get i
      have th : ∀ i, M.mem (ts i) d.W := Fin.cases t (Fin.cases t₁ (Fin.cases t₂ (fun i => Fin.elim0 i)))
      have sh : ∀ i, M.mem (ss i) d.W := Fin.cases s (Fin.cases s₁ (Fin.cases s₂ (fun i => Fin.elim0 i)))
      have cs : ∀ i, opp (ts i) (ss i) := Fin.cases c (Fin.cases c₁ (Fin.cases c₂ (fun i => Fin.elim0 i)))
      have law := co_family_template_conj_l CM ZE e ei ef d hw ba (T := ts) (S := ss) th sh
        (fun i => gc (cs i)) (fun i => xc (th i) (sh i) (cs i))
        (fun w hw => (r.value_l CM w hw).trans (and_congr (r₁.value_l CM w hw).symm (r₂.value_l CM w hw).symm))
      exact (law v hv).trans (and_congr (ih T₁ S₁ t₁ s₁ r₁ c₁ v hv) (jh T₂ S₂ t₂ s₂ r₂ c₂ v hv))
    | @existsR n φ ih =>
      intro T S t s r c v hv
      obtain ⟨U,V,u,w,h,r'⟩ := d.templates (n+1) φ
      refine (co_family_template_exists_l CM d hw oβ t u r r' pow size τβ O gen e gb ei ef ec μβ vp wp wsize
        ba v hv).trans (exists_congr fun y => and_congr_right fun yC => ?_)
      let v' : Fin (n+1) → E.Domain := Fin.cases y v
      have hv' : ∀ i, E.mem (v' i) C := Fin.cases yC hv
      exact ih U V u w r' h v' hv'
    | @forallR n φ ih =>
      intro T S t s r c v hv
      obtain ⟨U,V,u,w,h,r'⟩ := d.templates (n+1) φ
      refine (co_family_template_forall_l CM d hw oβ t s u w r r' c h pow size τβ O gen e gb ei ef ec μβ vp wp wsize
        ba v hv).trans (forall_congr' fun y => imp_congr_right fun yC => ?_)
      let v' : Fin (n+1) → E.Domain := Fin.cases y v
      have hv' : ∀ i, E.mem (v' i) C := Fin.cases yC hv
      exact ih U V u w r' h v' hv'
  exact ⟨C,A',E',U',ba,aC,eC,pool,count,trees,base,aneg,old,oldE,fun n φ => by
    obtain ⟨T,S,tW,sW,com,r⟩ := d.templates n φ
    refine ⟨T,S,tW,sW,r,?_,lift T S tW sW com⟩
    intro v hv
    obtain ⟨a,na⟩ := num_exists_l KE n
    obtain ⟨s,ws⟩ := wt_seq_exists_l J KE v
    obtain ⟨b,bC,pack,_⟩ := rs_pack_exists_l ZE ba (num_mem_l ZE.1 ba.1 na) (ws.function_l J KE na hv)
    exact ⟨s,b,ws,bC,pack,(kq_value_iff_l ZE ws pack).trans (correct φ T S tW sW r com v hv)⟩⟩

end YesMetaZFC.SetTheory.Pmax
