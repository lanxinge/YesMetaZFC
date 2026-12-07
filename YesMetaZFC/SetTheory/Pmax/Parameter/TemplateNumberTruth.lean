import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberGraph
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.Model.SetTheory.Embedding.Reflect

/-! # 固定编号图上的有界公式真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 数字编号可重复表示同一对象。等号由全部前驱的精确比较解释，
    所以满射保持公式真值只需边图精确。 -/
private theorem kq_relation_cover_l {D R U : M.Domain}
    (hn : Nonempty {x : M.Domain // M.mem x U}) (f : {x : M.Domain // M.mem x D} → (rt_model_l U hn).Domain)
    (onto : Function.Surjective f) (edge : ∀ a b, Rd_entry_d a.val b.val R ↔ M.mem (f a).val (f b).val)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (w : Fin n → {x : M.Domain // M.mem x D})
    (o : (rt_model_l U hn).Domain) :
    Rr_denote_d I D R φ (fun i => (w i).val) ↔ Formula.satisfies ⟨fun i => f (w i),fun _ => o⟩ φ := by
  have all (P : (rt_model_l U hn).Domain → Prop) :
      (∀ a : {x : M.Domain // M.mem x D}, P (f a)) ↔ ∀ x, P x :=
    ⟨fun h x => (onto x).elim fun a ha => ha ▸ h a,fun h a => h (f a)⟩
  induction φ with
  | falsum => exact (Formula.satisfies_falsum_iff _).symm
  | truth => exact (Formula.satisfies_truth_iff _).symm
  | mem s t =>
    obtain ⟨i,rfl⟩ := rt_term_l s closed.1
    obtain ⟨j,rfl⟩ := rt_term_l t closed.2
    rw [Formula.satisfies_mem_iff]
    exact edge (w i) (w j)
  | atom s _ t =>
    obtain_dep ⟨i,hi⟩ := rt_term_l (t 0) (closed 0)
    obtain_dep ⟨j,hj⟩ := rt_term_l (t 1) (closed 1)
    cases s with
    | extensionalEq =>
      rw [Formula.satisfies_atom_extensionalEq_iff]
      simp only [Rr_denote_d,hi,hj,Definitional.Term.eval]
      refine Iff.trans ?_ (all (fun x => M.mem x.val (f (w i)).val ↔ M.mem x.val (f (w j)).val))
      exact ⟨fun h a => (edge a (w i)).symm.trans ((h _ a.property).trans (edge a (w j))),
        fun h a ha => (edge ⟨a,ha⟩ (w i)).trans ((h ⟨a,ha⟩).trans (edge ⟨a,ha⟩ (w j)).symm)⟩
    | subset =>
      rw [Formula.satisfies_atom_subset_iff]
      simp only [Rr_denote_d,hi,hj,Definitional.Term.eval]
      refine Iff.trans ?_ (all (fun x => M.mem x.val (f (w i)).val → M.mem x.val (f (w j)).val))
      exact ⟨fun h a ha => (edge a (w j)).mp (h _ a.property ((edge a (w i)).mpr ha)),
        fun h a ha hb => (edge ⟨a,ha⟩ (w j)).mpr (h ⟨a,ha⟩ ((edge ⟨a,ha⟩ (w i)).mp hb))⟩
  | neg φ ih => exact (not_congr (ih closed w)).trans (Formula.satisfies_neg_iff ..).symm
  | conj φ ψ ih jh => exact (and_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_conj_iff ..).symm
  | disj φ ψ ih jh => exact (or_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_disj_iff ..).symm
  | imp φ ψ ih jh => exact (imp_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_imp_iff ..).symm
  | iff φ ψ ih jh => exact (iff_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_iff_iff ..).symm
  | @existsE n φ ih =>
    refine Iff.trans ?_ (Formula.satisfies_exists_iff ..).symm
    have read (a : {x : M.Domain // M.mem x D}) : Rr_denote_d I D R φ (Fin.cases a.val (fun i => (w i).val)) ↔
        Formula.satisfies ((⟨fun i => f (w i),fun _ => o⟩ : Env (rt_model_l U hn) _).push (f a)) φ := by
      let u : Fin (n+1) → {x : M.Domain // M.mem x D} := Fin.cases a w
      have old : (fun i => (u i).val) = Fin.cases a.val (fun i => (w i).val) :=
        funext (Fin.cases rfl (fun _ => rfl))
      refine ((Iff.of_eq (congrArg (Rr_denote_d I D R φ) old)).symm.trans (ih closed u)).trans ?_
      exact Formula.closed_env_l φ closed (funext (Fin.cases rfl (fun _ => rfl)))
    exact ⟨fun ⟨a,ha,h⟩ => ⟨f ⟨a,ha⟩,(read ⟨a,ha⟩).mp h⟩,fun ⟨x,hx⟩ => by
      obtain ⟨a,rfl⟩ := onto x
      exact ⟨a.val,a.property,(read a).mpr hx⟩⟩
  | @forallE n φ ih =>
    refine Iff.trans ?_ (Formula.satisfies_forall_iff ..).symm
    have read (a : {x : M.Domain // M.mem x D}) : Rr_denote_d I D R φ (Fin.cases a.val (fun i => (w i).val)) ↔
        Formula.satisfies ((⟨fun i => f (w i),fun _ => o⟩ : Env (rt_model_l U hn) _).push (f a)) φ := by
      let u : Fin (n+1) → {x : M.Domain // M.mem x D} := Fin.cases a w
      have old : (fun i => (u i).val) = Fin.cases a.val (fun i => (w i).val) :=
        funext (Fin.cases rfl (fun _ => rfl))
      refine ((Iff.of_eq (congrArg (Rr_denote_d I D R φ) old)).symm.trans (ih closed u)).trans ?_
      exact Formula.closed_env_l φ closed (funext (Fin.cases rfl (fun _ => rfl)))
    exact ⟨fun h x => (onto x).elim fun a ha => ha ▸ (read a).mp (h _ a.property),
      fun h a ha => (read ⟨a,ha⟩).mpr (h (f ⟨a,ha⟩))⟩

/-- 同一个旧数字载体、任意新实数列及实际边图，计算原有界公式。 -/
theorem Kq_num_domain_d.truth_l {E : Structure.{v}} (ZE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω : M.Domain} {n : Nat} (c : Kq_num_domain_d Z ω n)
    (hw : M.IsOmega ω) (hw' : E.IsOmega (e ω)) (r : Fin n → E.Domain) (fr : ∀ i, Fn0_d (e ω) (e ω) (r i))
    {R : E.Domain}
    (read : ∀ a b, E.mem a (e c.D) → E.mem b (e c.D) →
      (Rd_entry_d a b R ↔ Kq_old_link_d (e c.V) (e c.H) a b ∨
        ∃ i, b = e (c.tag i) ∧ Kq_slot_link_d (e c.V) (e c.H) (r i) a))
    (φ : Formula 1 n) (hc : φ.FreeClosed) (hδ : φ.IsDelta0) (free : E.Domain) :
    Rr_denote_d (kp_pair_l (ZF.modelsKP ZE)) (e c.D) R φ (e ∘ c.tag) ↔
      Formula.satisfies ⟨r,fun _ => free⟩ φ := by
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  have member {x a : M.Domain} := image_member_l e ei ef (a := x) (b := a)
  have cv : E.TransitiveSet (e c.V) := image_transitive_l e ef (v_transitive_l I c.rank)
  have contain x (hx : E.mem x (e c.D)) :
      E.mem x (e c.B) ∨ ∃ i, e (c.tag i) = x := by
    obtain ⟨a,ha,rfl⟩ := (ef c.D x).mp hx
    exact ((c.cover a).mp ha).imp member.mpr (fun ⟨i,hi⟩ => ⟨i,congrArg e hi⟩)
  have tagD i : E.mem (e (c.tag i)) (e c.D) := member.mpr ((c.cover _).mpr (.inr ⟨i,rfl⟩))
  have sep i : ¬ E.mem (e (c.tag i)) (e c.B) := fun h => c.separate i (member.mp h)
  have fH := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef c.decode.1.1
  have onto x (hx : E.mem x (e c.V)) :
      ∃ a, E.mem a (e c.B) ∧ Rd_entry_d a x (e c.H) := by
    obtain ⟨y,hy,rfl⟩ := (ef c.V x).mp hx
    obtain_dep ⟨a,ha,h⟩ := c.decode.2 y hy
    exact ⟨e a,member.mpr ha,(image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 a y c.H).mp h⟩
  have oldD a (ha : E.mem a (e c.B)) : E.mem a (e c.D) := by
    obtain ⟨x,hx,rfl⟩ := (ef c.B a).mp ha
    exact member.mpr ((c.cover x).mpr (.inl hx))
  have entry {i x} (h : E.mem x (r i)) : E.mem x (e c.V) := by
    obtain_dep ⟨k,b,p⟩ := (fn0_function_l KE (fr i)).1.1 x h
    obtain_dep ⟨kw,bw⟩ := (fr i).bound_l ⟨x,p,h⟩
    obtain ⟨k₀,kω,rfl⟩ := (ef ω k).mp kw
    obtain ⟨b₀,bω,rfl⟩ := (ef ω b).mp bw
    obtain ⟨x₀,p₀⟩ := (I).total k₀ b₀
    have eq := kpair_unique_l E ZE.1 p (image_kpair_l e ef p₀)
    have lim : M.IsLimitOrdinal ω := ⟨hw.isOrdinal K,hw.1.1.elim fun o h => ⟨o,h.2⟩,
      fun k kw => (hw.1.2 k kw).elim fun b h => ⟨b,h.2,h.1.predecessor_mem⟩⟩
    exact eq.symm ▸ member.mpr (ZF.v_kpair_mem_l Z lim c.rank
      (ZF.v_ordinal_mem_l I Z c.rank kω) (ZF.v_ordinal_mem_l I Z c.rank bω) p₀)
  have outside i : ¬ E.mem (r i) (e c.V) := by
    intro h
    obtain_dep ⟨x,hx,eq⟩ := (ef c.V (r i)).mp h
    exact (rc_real_rank_l Z hw c.rank ((rq_fn_image_l Z ZE e ei ef ω ω x).mpr (eq.symm ▸ fr i))).2 hx
  obtain_dep ⟨F,_,ls⟩ := ZF.finite_params_l J ZE hw' r
  obtain_dep ⟨U,hu⟩ := KP.exists_unionOfTwo KE (e c.V) F
  have vals x : E.mem x U ↔ E.mem x (e c.V) ∨ ∃ i, r i = x := (hu x).trans (or_congr_right (ls x))
  have inV {y x : E.Domain} (hy : E.mem y U) (h : E.mem x y) : E.mem x (e c.V) :=
    ((vals y).mp hy).elim (fun h' => cv y h' x h) (fun ⟨i,eq⟩ => entry (i := i) (eq.symm ▸ h))
  have older : E.MemberSubset (e c.V) U := fun x hx => (vals x).mpr (.inl hx)
  have tr : E.TransitiveSet U := fun x hx y hy => older y (inV hx hy)
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  let o' : {x : E.Domain // E.mem x U} :=
    ⟨e o,older _ (member.mpr (ZF.v_ordinal_mem_l I Z c.rank ow))⟩
  let hn : Nonempty {x : E.Domain // E.mem x U} := ⟨o'⟩
  let dec (a x : E.Domain) : Prop := Rd_entry_d a x (e c.H) ∨ ∃ i, a = e (c.tag i) ∧ x = r i
  have unique {a x y} (h : dec a x) (h' : dec a y) : x = y := by
    rcases h with h | ⟨i,ai,xi⟩ <;> rcases h' with h' | ⟨j,aj,yj⟩
    · exact fH.1.2 a x y h h'
    · exact (sep j (aj ▸ fH.input_mem_of_pairMember h)).elim
    · exact (sep i (ai ▸ fH.input_mem_of_pairMember h')).elim
    · exact xi.trans ((congrArg r (c.distinct (ei (ai.symm.trans aj)))).trans yj.symm)
  have total (a : {x : E.Domain // E.mem x (e c.D)}) :
      ∃ x : (rt_model_l U hn).Domain, dec a.val x.val := by
    rcases contain a.val a.property with aB | ⟨i,ai⟩
    · obtain_dep ⟨x,xV,h⟩ := fH.2.2 a.val aB
      exact ⟨⟨x,older x xV⟩,.inl h⟩
    · exact ⟨⟨r i,(vals _).mpr (.inr ⟨i,rfl⟩)⟩,.inr ⟨i,ai.symm,rfl⟩⟩
  obtain_dep ⟨f,df⟩ := Classical.axiomOfChoice total
  have surj : Function.Surjective f := by
    intro x
    rcases (vals x.val).mp x.property with xV | ⟨i,xi⟩
    · obtain_dep ⟨a,aB,ax⟩ := onto x.val xV
      exact ⟨⟨a,oldD a aB⟩,Subtype.ext (unique (df ⟨a,oldD a aB⟩) (.inl ax))⟩
    · exact ⟨⟨e (c.tag i),tagD i⟩,Subtype.ext (unique (df ⟨e (c.tag i),tagD i⟩)
        (.inr ⟨i,rfl,xi.symm⟩))⟩
  have edges (a b : {x : E.Domain // E.mem x (e c.D)}) :
      Rd_entry_d a.val b.val R ↔ E.mem (f a).val (f b).val := by
    refine (read _ _ a.property b.property).trans ⟨?_,?_⟩
    · rintro (⟨x,hx,y,hy,ax,by₀,xy⟩ | ⟨i,bi,x,hx,ax,xr⟩)
      · exact (unique (df a) (.inl ax)).symm ▸ (unique (df b) (.inl by₀)).symm ▸ xy
      · exact (unique (df a) (.inl ax)).symm ▸ (unique (df b) (.inr ⟨i,bi,rfl⟩)).symm ▸ xr
    · intro h
      rcases df a with ax | ⟨i,ai,xi⟩
      · rcases df b with by₀ | ⟨j,bj,yj⟩
        · exact .inl ⟨(f a).val,fH.output_mem_of_pairMember ax,(f b).val,fH.output_mem_of_pairMember by₀,ax,by₀,h⟩
        · exact .inr ⟨j,bj,(f a).val,fH.output_mem_of_pairMember ax,ax,yj ▸ h⟩
      · exact (outside i (xi ▸ inV (f b).property h)).elim
  let w (i : Fin n) : {x : E.Domain // E.mem x (e c.D)} := ⟨e (c.tag i),tagD i⟩
  have here := kq_relation_cover_l ZE (hn := hn) f surj edges φ hc w o'
  have image := rt_model_delta_l tr hn hδ (⟨fun i => f (w i),fun _ => o'⟩ : Env (rt_model_l U hn) n)
  exact here.trans (image.trans (Formula.closed_env_l φ hc (funext fun i => unique (df (w i)) (.inr ⟨i,rfl,rfl⟩))))

end YesMetaZFC.SetTheory.Pmax
