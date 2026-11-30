import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # KP 加幂集中的有限初段坍缩 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (kp : M.Models KP)
local notation "I" => kp_pair_l kp
include kp

/-- KP 内的全部自然数逐个是零或某个内部自然数的后继。 -/
theorem wfc_omega_cases_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∀ n, M.mem n ω → (∀ x, ¬ M.mem x n) ∨ ∃ j, M.mem j ω ∧ M.SuccessorOf n j := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .disj (Formula.forallMem .newest .falsum)
      (Formula.existsMem (.bound 1) (KP.succ0_m (.bound 1) .newest))
    delta0 := deltaₛ .disj (.forallMem _ .falsum) (.existsMem _ (KP.succ0_delta_l ..)) }
  have sat n : φ.toUnarySchema.denote ρ n ↔ (∀ x, ¬ M.mem x n) ∨ ∃ j, M.mem j ω ∧ M.SuccessorOf n j := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_falsum_iff,Formula.satisfies_existsMem_iff,KP.succ0_sat_l kp.1]
    rfl
  have all := hw.induction (fun n => φ.toUnarySchema.denote ρ n)
    (KP.separation_exists_d kp φ ρ ω) (fun n hn => (sat n).mpr (.inl hn))
    (fun n hn _ s hs => (sat s).mpr (.inr ⟨n,hn,hs⟩))
  exact fun n hn => (sat n).mp (all n hn)

/-- 原有限初段条件族由 ω×X 的一个幂集分离。顺序仍为反向包含。 -/
theorem wfc_order_l {ω X : M.Domain}
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (hw : M.IsOmega ω) :
    ∃ B R, Fseq_space_d I ω X B ∧ Cond_order_d M B R B ∧
      ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := by
  obtain ⟨B,space⟩ := KP.fseq_space_exists_l kp power hw X
  let ψ : Delta0BinarySchema 0 := {code := closedₛ Formula.subset .newest (.bound 1),delta0 := deltaₛ .atom ..}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => B⟩
  obtain ⟨R,hR⟩ := rw_rel_exists_l kp ψ η B
  have order p q : Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p :=
    (hR.entry_l kp).trans (and_congr_right fun _ => and_congr_right fun _ =>
      readₛ Formula.satisfies_subset_iff ((η.push p).push q) .newest (.bound 1))
  exact ⟨B,R,space,⟨fun p hp => (order p p).mpr ⟨hp,hp,fun _ h => h⟩,
    fun p q r hp _ hr pq qr => (order p r).mpr ⟨hp,hr,fun x hx =>
      ((order p q).mp pq).2.2 x (((order q r).mp qr).2.2 x hx)⟩,
    fun p _ pB => (KP.mem_irrefl_d kp B ((order p B).mp pB).2.1).elim⟩,order⟩

/-- 整段补值一次分离。做法适用于所有内部有限长度。 -/
theorem wfc_fill_l {n m X p x : M.Domain} (fn : Fn0_d n X p)
    (nm : M.MemberSubset n m) (xX : M.mem x X) :
    ∃ q, Fn0_d m X q ∧ M.MemberSubset p q ∧
      ∀ i, M.mem i m → ¬ M.mem i n → Rd_entry_d i x q := by
  let ρ : Env M 3 := ⟨fun i => [n,p,x].get i,fun _ => x⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 4)))
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..) (.conj (.neg (.mem ..)) (.atom ..)) }
  have read i y : (S1_binary.of_delta0 φ).schema.denote ρ i y ↔
      Rd_entry_d i y p ∨ (¬ M.mem i n ∧ y = x) := by
    rw [S1_binary.of_delta0_sat_l]
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,rd_entry0_sat_l kp.1,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq kp.1]
    rfl
  obtain ⟨q,g,edge⟩ := s1_function_l kp (S1_binary.of_delta0 φ) ρ m X
    (fun i _ => by
      classical
      by_cases hi : M.mem i n
      · obtain ⟨y,_,e⟩ := fn.2.1 i hi
        exact ⟨y,(read i y).mpr (.inl e)⟩
      · exact ⟨x,(read i x).mpr (.inr ⟨hi,rfl⟩)⟩)
    (fun i _ y z iy iz => by
      rcases (read i y).mp iy with a | ⟨hn,ey⟩ <;> rcases (read i z).mp iz with b | ⟨hn',ez⟩
      · exact (fn0_function_l kp fn).1.2 i y z a b
      · exact (hn' (fn.bound_l a).1).elim
      · exact (hn (fn.bound_l b).1).elim
      · exact ey.trans ez.symm)
    (fun i _ y h => ((read i y).mp h).elim (fun h => (fn.bound_l h).2) (fun h => h.2.symm ▸ xX))
  refine ⟨q,g,fun a ha => ?_,fun i hm hn => (edge i x).mpr ⟨hm,(read i x).mpr (.inr ⟨hn,rfl⟩)⟩⟩
  obtain ⟨i,hi,y,_,pair⟩ := fn.1 a ha
  obtain ⟨b,hb,bq⟩ := (edge i y).mpr ⟨nm i hi,(read i y).mpr (.inl ⟨a,pair,ha⟩)⟩
  exact (kpair_unique_l M kp.1 hb pair) ▸ bq

variable {ω X B R : M.Domain} {G : M.Domain → Prop}
  (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l kp) ω X B)
  (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)

include order in
private theorem wfc_below_l {p q : M.Domain}
    (hp : M.mem p B) (hq : M.mem q B) (sub : M.MemberSubset p q) : Below_d M B R B q p :=
  ⟨hq,fun eq => KP.mem_irrefl_d kp B (eq ▸ hq),(order q p).mpr ⟨hq,hp,sub⟩⟩

include hw space order

private theorem wfc_extend_input_l (inh : ∃ x, M.mem x X) {i p : M.Domain}
    (hi : M.mem i ω) (hp : M.mem p B) : ∃ q, Below_d M B R B q p ∧ ∃ x, Rd_entry_d i x q := by
  classical
  obtain ⟨n,hn,fn⟩ := (space p).mp hp
  by_cases h : M.mem i n
  · exact ⟨p,wfc_below_l kp order hp hp (fun _ h => h),(fn.2.2 i h).imp fun _ h => h.2⟩
  · obtain ⟨x,xX⟩ := inh
    obtain ⟨j,s,hj⟩ := hw.1.2 i hi
    have nj : M.MemberSubset n j := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare n hn i hi with eq | lt | gt
      · exact fun a ha => (s a).mpr (.inl ((eq a).mp ha))
      · exact fun a ha => (s a).mpr (.inl ((hw.members_areOrdinals kp i hi).transitive n lt a ha))
      · exact (h gt).elim
    obtain ⟨q,f,pq,fill⟩ := wfc_fill_l kp (fn0_of_function_l kp fn) nj xX
    exact ⟨q,wfc_below_l kp order hp ((space q).mpr ⟨j,hj,fn0_function_l kp f⟩) pq,x,fill i s.predecessor_mem h⟩

private theorem wfc_extend_output_l {x p : M.Domain} (hx : M.mem x X) (hp : M.mem p B) :
    ∃ q, Below_d M B R B q p ∧ ∃ i, Rd_entry_d i x q := by
  obtain ⟨n,hn,fn⟩ := (space p).mp hp
  obtain ⟨j,s,hj⟩ := hw.1.2 n hn
  obtain ⟨q,f,pq,fill⟩ := wfc_fill_l kp (fn0_of_function_l kp fn)
    (fun i hi => (s i).mpr (.inl hi)) hx
  exact ⟨q,wfc_below_l kp order hp ((space q).mpr ⟨j,hj,fn0_function_l kp f⟩) pq,
    n,fill n s.predecessor_mem (KP.mem_irrefl_d kp n)⟩

/-- 两类稠密集由原有限条件和实际分离形成。 -/
theorem wfc_generic_total_l (sep : Sep_schema_d M) (g : Generic_d M B R B G) (inh : ∃ x, M.mem x X) :
    (∀ i, M.mem i ω → ∃ p, G p ∧ ∃ x, Rd_entry_d i x p) ∧
    ∀ x, M.mem x X → ∃ p, G p ∧ ∃ i, Rd_entry_d i x p := by
  obtain ⟨p,hp⟩ := g.inhabited
  constructor
  · intro i hi
    let φ : UnarySchema 1 := {code := closedₛ .existsE (rd_entry0_m (.bound 2) .newest (.bound 1))}
    let ρ : Env M 1 := ⟨fun _ => i,fun _ => i⟩
    have sat q : φ.denote ρ q ↔ ∃ x, Rd_entry_d i x q := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,rd_entry0_sat_l kp.1]; rfl
    exact generic_pick_sep_l sep g ⟨1,φ,ρ,sat⟩ hp (fun q hq =>
      wfc_extend_input_l kp hw space order inh hi hq.1)
  · intro x hx
    let φ : UnarySchema 1 := {code := closedₛ .existsE (rd_entry0_m .newest (.bound 2) (.bound 1))}
    let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    have sat q : φ.denote ρ q ↔ ∃ i, Rd_entry_d i x q := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,rd_entry0_sat_l kp.1]; rfl
    exact generic_pick_sep_l sep g ⟨1,φ,ρ,sat⟩ hp (fun q hq =>
      wfc_extend_output_l kp hw space order hx hq.1)

omit hw space order in
/-- 有界函数图在成员满嵌入下保留。 -/
theorem image_fn0_weak_iff_l {N : Structure.{v}} (ext : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n X p : M.Domain} : Fn0_d n X p ↔ Fn0_d (e n) (e X) (e p) := by
  let ρ : Env M 3 := ⟨fun i => [n,X,p].get i,fun _ => n⟩
  let φ := fn0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  exact (fn0_sat_l kp.1 ρ ..).symm.trans
    ((delta0_image_l e ei full (fn0_delta_l ..) ρ (φ := φ)).trans (fn0_sat_l ext (image_env_l e ρ) ..))

omit hw space order in
theorem image_fn0_weak_l {N : Structure.{v}} (ext : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n X p : M.Domain} (fn : Fn0_d n X p) : Fn0_d (e n) (e X) (e p) :=
  (image_fn0_weak_iff_l kp ext e ei full).mp fn

omit hw space order in
/-- 外部良基的自然数层上，每张背景有限函数图都有精确的地面图。 -/
theorem image_finite_function_weak_pull_l {N : Structure.{v}} (ext : Extensional N) (wf : WellFounded M.mem)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω X n : M.Domain} {f : N.Domain} (hω : M.IsOmega ω) (hn : M.mem n ω)
    (fn : Fn0_d (e n) (e X) f) : ∃ p, Fn0_d n X p ∧ e p = f := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  have lift {i x p : M.Domain} (h : Rd_entry_d i x p) : Rd_entry_d (e i) (e x) (e p) :=
    (image_entry_iff_l e ei full (KP.exists_pair kp) ext i x p).mp h
  have pull (n : M.Domain) : M.mem n ω → ∀ f : N.Domain,
      (∀ i, M.mem i n → ∃ x, N.mem x (e X) ∧ Rd_entry_d (e i) x f) →
      ∃ p, Fn0_d n X p ∧ ∀ i x, Rd_entry_d i x p → Rd_entry_d (e i) (e x) f := by
    induction n using wf.induction with
    | h n ih =>
      intro nw f values
      rcases wfc_omega_cases_l kp hω n nw with zero | ⟨i,iw,s⟩
      · have p : Fn0_d n X n := ⟨fun a ha => (zero a ha).elim,fun a ha => (zero a ha).elim,
          fun a ha => (zero a ha).elim⟩
        exact ⟨n,p,fun a x ax => (zero a (p.bound_l ax).1).elim⟩
      · have sub k (hk : M.mem k i) := (s k).mpr (.inl hk)
        obtain ⟨q,qq,read⟩ := ih i s.predecessor_mem iw f (fun k hk => values k (sub k hk))
        obtain ⟨y,yX,iy⟩ := values i s.predecessor_mem
        obtain ⟨x,xX,rfl⟩ := (full X y).mp yX
        obtain ⟨r,fr,qr,fill⟩ := wfc_fill_l kp qq sub xX
        refine ⟨r,fr,fun j z jz => ?_⟩
        rcases (s j).mp (fr.bound_l jz).1 with ji | same
        · obtain ⟨v,_,u,c,hu⟩ := qq.2.1 j ji
          have eq := (fn0_function_l kp fr).1.2 j v z ⟨u,c,qr u hu⟩ jz
          exact eq ▸ read j v ⟨u,c,hu⟩
        · have eq := kp.1.eq_of_same_members j i same
          subst j
          have eq := (fn0_function_l kp fr).1.2 i x z (fill i s.predecessor_mem (KP.mem_irrefl_d kp i)) jz
          exact eq ▸ iy
  obtain ⟨p,pp,read⟩ := pull n hn f (fun j hj => fn.2.1 (e j) (mem.mpr hj))
  have eq : e p = f := (image_fn0_weak_l kp ext e ei full pp).ext_l ext fn (fun a ha => by
    obtain ⟨j,ji,rfl⟩ := (full n a).mp ha
    obtain ⟨x,_,jx⟩ := pp.2.1 j ji
    exact ⟨e x,lift jx,read j x jx⟩)
  exact ⟨p,pp,eq⟩

omit hw space order in
/-- 有限初段条件的规范像包含目标中的全部有限序列。沿旧 ω 的外部基础逐个取回前缀，
    地面只需 KP，目标只需外延性。逐坐标读取目标原函数图即可。 -/
theorem image_fseq_weak_l {N : Structure.{v}} (ext : Extensional N) (wf : _root_.WellFounded M.mem)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (hω : M.IsOmega ω) (hspace : Fseq_space_d (kp_pair_l kp) ω X B) :
    ∀ f, N.mem f (e B) ↔ ∃ n, N.mem n (e ω) ∧ Fn0_d n (e X) f := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  intro f
  constructor
  · intro hf
    obtain ⟨p,hp,rfl⟩ := (full B f).mp hf
    obtain ⟨n,nw,fn⟩ := (hspace p).mp hp
    exact ⟨e n,mem.mpr nw,image_fn0_weak_l kp ext e ei full (fn0_of_function_l kp fn)⟩
  · rintro ⟨n,nw,fn⟩
    obtain ⟨i,iw,rfl⟩ := (full ω n).mp nw
    obtain ⟨p,pp,eq⟩ := image_finite_function_weak_pull_l kp ext wf e ei full hω iw fn
    exact (full B f).mpr ⟨p,(hspace p).mpr ⟨i,iw,fn0_function_l kp pp⟩,eq⟩

end YesMetaZFC.Model.Forcing.Internal
