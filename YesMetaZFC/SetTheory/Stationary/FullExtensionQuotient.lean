import YesMetaZFC.SetTheory.Stationary.FullExtensionData

/-! # 扩张内的实际有界塔商

先在真实代表集合上构造等价关系与成员关系，再收集等价类。每条商关系均
双向读回原始塔，故这个内部集合商没有预设良基性，也没有偷偷选择代表元。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {V P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)

noncomputable def Fe_bounded_d (V : M.Domain) (r : Ft_rep_m I G) : Prop :=
  M.mem r.graph V ∧ Fn0_d r.condition V r.graph

/-- 实际集合商的接口只记录已构造的图、载体和关系。 -/
structure Fe_quotient_d (e : M.Domain → E.Domain) (V : M.Domain) (A q C L : E.Domain) : Prop where
  representatives : ∀ x, E.mem x A ↔ ∃ r : Ft_rep_m I G, Fe_bounded_d hZF V r ∧ e r.graph = x
  function : Fn0_d A C q
  range : ∀ B, E.mem B C ↔ ∃ x, Rd_entry_d x B q
  relation : ∀ z, E.mem z L → ∃ B D, KPair_d E z B D ∧ E.mem B C ∧ E.mem D C
  equality : ∀ (r s : Ft_rep_m I G) B D, Fe_bounded_d hZF V r → Fe_bounded_d hZF V s →
    Rd_entry_d (e r.graph) B q → Rd_entry_d (e s.graph) D q →
      (B = D ↔ Ft_eq_d I r s)
  membership : ∀ (r s : Ft_rep_m I G) B D, Fe_bounded_d hZF V r → Fe_bounded_d hZF V s →
    Rd_entry_d (e r.graph) B q → Rd_entry_d (e s.graph) D q →
      (Rd_entry_d B D L ↔ Ft_mem_d I r s)

omit hZF order generic in
/-- 通过实际商图把代表上的关系送到商载体。 -/
theorem fe_quotient_relation_l (z : E.Models ZF) (q C B : E.Domain) :
    ∃ L, E.IsSetRelationOn (kp_pair_l (ZF.modelsKP z)) L C ∧ ∀ D F,
      Rd_entry_d D F L ↔ E.mem D C ∧ E.mem F C ∧ ∃ x y,
        Rd_entry_d x D q ∧ Rd_entry_d y F q ∧ Rd_entry_d x y B := by
  let ρ : Env E 2 := ⟨Fin.cases B (fun _ => q),fun _ => C⟩
  let φ : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ x y,
    ⌜rd_entry_m⌝ₚ(x,⌜Term.bound 1⌝ₛ,⌜Term.bound 3⌝ₛ) ∧
    ⌜rd_entry_m⌝ₚ(y,⌜Term.bound 0⌝ₛ,⌜Term.bound 3⌝ₛ) ∧
    ⌜rd_entry_m⌝ₚ(x,y,⌜Term.bound 2⌝ₛ)⟫ }
  have sat D F : φ.denote ρ D F ↔ ∃ x y,
      Rd_entry_d x D q ∧ Rd_entry_d y F q ∧ Rd_entry_d x y B := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry_sat_l z.1]
    rfl
  obtain_dep ⟨L,rel,law⟩ := ZF.exists_setRelationOn_of_denote z (kp_pair_l (ZF.modelsKP z)) φ ρ C
  exact ⟨L,rel,fun D F => (law D F).trans (and_congr_right fun _ => and_congr_right fun _ => sat D F)⟩

omit order generic in
theorem fe_quotient_exists_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M P R P G) {H : E.Domain}
    (hH : ∀ y, E.mem y H ↔ ∃ a, G a ∧ e a = y) (V : M.Domain) :
    ∃ A q C L, Fe_quotient_d hZF (G := G) e V A q C L := by
  obtain_dep ⟨A,allowed⟩ := fe_allowed_exists_l hE (e V) (e V) H
  obtain_dep ⟨W₁,Q₁,T₁,table₁⟩ := fe_table_exists_l hZF true V P V
  obtain_dep ⟨W₀,Q₀,T₀,table₀⟩ := fe_table_exists_l hZF false V P V
  obtain_dep ⟨S,srel,sread⟩ := fe_selected_relation_l hE A H (e T₁)
  obtain_dep ⟨B,brel,bread⟩ := fe_selected_relation_l hE A H (e T₀)
  have reps x : E.mem x A ↔ ∃ r : Ft_rep_m I G, Fe_bounded_d hZF V r ∧ e r.graph = x := by
    constructor
    · intro hx
      obtain_dep ⟨r,hr,fr,eq⟩ := fe_allowed_rep_l hZF hE.1 e inj full hH allowed hx
      exact ⟨r,⟨hr,fr⟩,eq⟩
    · rintro ⟨r,hr,rfl⟩
      exact (fe_allowed_read_l hZF.1 hE.1 e inj full hH allowed r.graph).mpr
        ⟨hr.1,r.condition,r.generic,hr.2⟩
  have eqread (r s : Ft_rep_m I G) (hr : Fe_bounded_d hZF V r) (hs : Fe_bounded_d hZF V s) :
      Rd_entry_d (e r.graph) (e s.graph) S ↔ Ft_eq_d I r s := by
    rw [sread, and_iff_right ((reps _).mpr ⟨r,hr,rfl⟩), and_iff_right ((reps _).mpr ⟨s,hs,rfl⟩)]
    exact fe_selected_atom_l hZF hE.1 e inj full hH table₁ (fun a ha => (generic.proper a ha).1) hr.1 hs.1 hr.2 hs.2
  have memread (r s : Ft_rep_m I G) (hr : Fe_bounded_d hZF V r) (hs : Fe_bounded_d hZF V s) :
      Rd_entry_d (e r.graph) (e s.graph) B ↔ Ft_mem_d I r s := by
    rw [bread, and_iff_right ((reps _).mpr ⟨r,hr,rfl⟩), and_iff_right ((reps _).mpr ⟨s,hs,rfl⟩)]
    exact fe_selected_atom_l hZF hE.1 e inj full hH table₀ (fun a ha => (generic.proper a ha).1) hr.1 hs.1 hr.2 hs.2
  have equiv : Qt_equiv_d A S := by
    constructor
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := (reps x).mp hx
      exact (eqread r r hr hr).mpr (ft_eq_refl_l hZF r)
    · intro x y xy
      obtain ⟨r,hr,rfl⟩ := (reps x).mp ((sread x y).mp xy).1
      obtain ⟨s,hs,rfl⟩ := (reps y).mp ((sread _ y).mp xy).2.1
      exact (eqread s r hs hr).mpr (((eqread r s hr hs).mp xy).symm_l hZF)
    · intro x y z xy yz
      obtain ⟨r,hr,rfl⟩ := (reps x).mp ((sread x y).mp xy).1
      obtain ⟨s,hs,rfl⟩ := (reps y).mp ((sread _ y).mp xy).2.1
      obtain ⟨t,ht,rfl⟩ := (reps z).mp ((sread _ z).mp yz).2.1
      exact (eqread r t hr ht).mpr (((eqread r s hr hs).mp xy).trans_l hZF order generic
        ((eqread s t hs ht).mp yz))
  obtain_dep ⟨q,C,quot⟩ := qt_map_exists_l hE A S
  have kernel (r s : Ft_rep_m I G) (hr : Fe_bounded_d hZF V r) (hs : Fe_bounded_d hZF V s)
      {D F} (rd : Rd_entry_d (e r.graph) D q) (sf : Rd_entry_d (e s.graph) F q) :
      D = F ↔ Ft_eq_d I r s := (quot.kernel_l hE.1 equiv rd sf).trans (eqread r s hr hs)
  obtain_dep ⟨L,lrel,lread⟩ := fe_quotient_relation_l hE q C B
  refine_pack ⟨A,q,C,L,reps,quot.function,quot.range,?_,fun r s D F hr hs rd sf => kernel r s hr hs rd sf,?_⟩
  · intro z hz
    obtain_dep ⟨D,F,code⟩ := lrel.1 z hz
    obtain_dep ⟨hD,hF⟩ := lrel.2 D F ⟨z,code,hz⟩
    exact ⟨D,F,code,hD,hF⟩
  · intro r s D F hr hs rd sf
    change Rd_entry_d D F L ↔ _
    rw [lread, and_iff_right (quot.function.bound_l rd).2, and_iff_right (quot.function.bound_l sf).2]
    constructor
    · rintro ⟨x,y,xd,yf,xy⟩
      obtain ⟨r',hr',rfl⟩ := (reps x).mp (quot.function.bound_l xd).1
      obtain ⟨s',hs',rfl⟩ := (reps y).mp (quot.function.bound_l yf).1
      exact (ft_atom_congr_l hZF order generic ((kernel r' r hr' hr xd rd).mp rfl)
        ((kernel s' s hs' hs yf sf).mp rfl)).mp ((memread r' s' hr' hs').mp xy)
    · intro rs
      exact ⟨e r.graph,e s.graph,rd,sf,(memread r s hr hs).mpr rs⟩

include order generic in
/-- 真实 forcing extension 提供前面全部对象的实例。 -/
theorem fe_extension_quotient_l (O : Cond_order_d M P R P)
    (V : M.Domain) : let E := extension_l M hZF P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ A q C L, Fe_quotient_d hZF (G := G) e V A q C L := by
  obtain_dep ⟨b,hb⟩ := generic.inhabited
  obtain_dep ⟨e,checks,full,inj⟩ := check_map_l O hZF generic hb
  have ground a := (gval_check_map_l O hZF generic hb e checks a (e a)).mpr rfl
  obtain_dep ⟨H,hH,_⟩ := generic.value_set_l hZF O e ground
  have hE := preserves_zf_l O hZF generic
  exact ⟨e,inj,full,ground,fe_quotient_exists_l hZF hE e inj full order generic hH V⟩

end YesMetaZFC.SetTheory.Stationary
