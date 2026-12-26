import YesMetaZFC.SetTheory.InnerModel.Relative.LarSeed
import YesMetaZFC.SetTheory.InnerModel.HOD.Models
import YesMetaZFC.SetTheory.InnerModel.OD.BinaryParameters
open scoped YesMetaZFC.Tactic.Slim

/-! # 二元种子上的序数定义与有限实数参数

在 P = B ∪ {A} 上作遗传序数定义。P 的有限列可用 B 的有限列代替，
因为标记 A 出现位置的内部有限自然数集本身序数可定义。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

section
variable (kp : M.Models KP) {ω B : M.Domain} (hw : M.IsOmega ω)
  (family : ∀ x, M.mem x B → Fn0_d ω ω x)
include kp hw

private theoremₛ lar_not_fn_pair_l {P a b} (pair : Pair_d M P a b) : ¬ Fn0_d ω ω P := by
  intro f
  obtain ⟨i,zero,hi⟩ := hw.1.1
  obtain ⟨j,one,hj⟩ := hw.1.2 i hi
  obtain ⟨k,two,hk⟩ := hw.1.2 j hj
  have ij : i ≠ j := fun e => zero i (e.symm ▸ one.predecessor_mem)
  have ik : i ≠ k := fun e => zero j (e.symm ▸ two.predecessor_mem)
  have jk : j ≠ k := fun e => KP.mem_irrefl_d kp j (e.symm ▸ two.predecessor_mem)
  obtain ⟨_,_,x,s,sx⟩ := f.2.1 i hi
  obtain ⟨_,_,y,t,ty⟩ := f.2.1 j hj
  obtain ⟨_,_,z,u,uz⟩ := f.2.1 k hk
  have xy : x ≠ y := fun e => ij (kpair_injective_l M s (e.symm ▸ t)).1
  have xz : x ≠ z := fun e => ik (kpair_injective_l M s (e.symm ▸ u)).1
  have yz : y ≠ z := fun e => jk (kpair_injective_l M t (e.symm ▸ u)).1
  rcases (pair x).mp sx with rfl | rfl <;> rcases (pair y).mp ty with rfl | rfl <;>
    rcases (pair z).mp uz with rfl | rfl <;> contradiction

private theoremₛ lar_not_fn_ord_l {x} (ord : M.IsOrdinal x) : ¬ Fn0_d ω ω x := by
  intro f
  obtain ⟨i,_,hi⟩ := hw.1.1
  obtain ⟨_,_,_,pair,h⟩ := f.2.1 i hi
  exact KPair_d.not_transitive_l M (KP.mem_irrefl_d kp) pair (ord.mem h).transitive

include family

theoremₛ lar_not_fn_subset_l {A} (sub : M.MemberSubset A B) : ¬ Fn0_d ω ω A := by
  intro f
  obtain ⟨i,_,hi⟩ := hw.1.1
  obtain ⟨_,_,p,⟨_,_,_,_,pair⟩,h⟩ := f.2.1 i hi
  exact lar_not_fn_pair_l kp hw pair (family p (sub p h))

/-- S 的实数恰为 B 的成员，S 中的非空真 B 子集至多有一个。 -/
theoremₛ lar_seed_subsets_l {A S} (ne : ∃ y, M.mem y B) (sub : M.MemberSubset A B)
    (tc : Lar_tc_d A B S) :
    (∀ y, M.mem y B ↔ M.mem y S ∧ Fn0_d ω ω y) ∧
    (∀ z, M.mem z S → M.MemberSubset z B → (∀ u, ¬ M.mem u z) ∨ z = B ∨ z = A) := by
  have shape := ((rf_lar_seed0_iff_l kp (hw.transitive kp) family ne sub).mpr tc).2.2.2
  have pred {z p r} (hr : M.mem r B) (hp : M.mem p r) (hz : M.mem z p) :
      (∃ a b, Pair_d M z a b) ∧ M.MemberSubset z ω := by
    obtain ⟨a,ha,b,hb,s,t,hs,ht,pair⟩ := (family r hr).1 p hp
    rcases (pair z).mp hz with rfl | rfl
    · exact ⟨⟨a,a,fun x => (hs x).trans ⟨Or.inl,fun h => h.elim id id⟩⟩,
        fun x hx => (hs x).mp hx ▸ ha⟩
    · exact ⟨⟨a,b,ht⟩,fun x hx => ((ht x).mp hx).elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)⟩
  constructor
  · intro y
    refine ⟨fun hy => ⟨tc.1 B tc.2.2.1 y hy,family y hy⟩,?_⟩
    rintro ⟨hy,fy⟩
    rcases shape y hy with rfl | rfl | h | ⟨r,hr,h⟩ | ⟨r,hr,p,hp,h⟩ | h
    · exact (lar_not_fn_subset_l kp hw family sub fy).elim
    · exact (lar_not_fn_subset_l kp hw family (fun _ h => h) fy).elim
    · exact h
    · obtain ⟨_,_,_,_,_,_,_,_,pair⟩ := (family r hr).1 y h
      exact (lar_not_fn_pair_l kp hw pair fy).elim
    · obtain ⟨_,_,pair⟩ := (pred hr hp h).1
      exact (lar_not_fn_pair_l kp hw pair fy).elim
    · exact (lar_not_fn_ord_l kp hw (hw.members_areOrdinals kp y h) fy).elim
  · intro z hz zb
    rcases shape z hz with h | h | h | ⟨r,hr,h⟩ | ⟨r,hr,p,hp,h⟩ | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact (lar_not_fn_subset_l kp hw family zb (family z h)).elim
    · left
      intro x hx
      obtain ⟨_,_,pair⟩ := (pred hr h hx).1
      exact lar_not_fn_pair_l kp hw pair (family x (zb x hx))
    · exact .inl fun x hx => lar_not_fn_ord_l kp hw
        (hw.members_areOrdinals kp x ((pred hr hp h).2 x hx)) (family x (zb x hx))
    · exact .inl fun x hx => lar_not_fn_ord_l kp hw
        ((hw.members_areOrdinals kp z h).mem hx) (family x (zb x hx))

end
include hZF

theoremₛ ja_hereditary_l {k : Bool} {A S α Y : M.Domain}
    (seed : Ha_d k A S) (layer : Ja_d S α Y) : Ha_d k A Y := by
  let N := ha_model_l hZF k A
  let s : N.Domain := ⟨S,seed⟩
  let a : N.Domain := ⟨α,ha_ordinal_l hZF k A layer.1⟩
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full (x : N.Domain) y : M.mem y x.val ↔ ∃ z : N.Domain, N.mem z x ∧ z.val = y :=
    ⟨fun h => ⟨⟨y,ha_trans_l x.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have native : N.Models KPi := ZF.models_kpi_l (ha_model_zf_l hZF k A)
  haveₛ⟨U,hu⟩ := ja_value_exists_l (M := N) s native a
  have eq : U.val = Y := by balance [ja_value_image_l, ja_value_unique_l, ZF.models_kpi_l, layer.2]
  exact eq ▸ U.property

/-- 基集属于实际遗传参数模型时，整个相对 Jensen 并类包含于该模型。 -/
theoremₛ la_hereditary_l .. {A S x}
    (seed) (hx : La_d S x) : Ha_d k A x := by
  haveₛ⟨α,Y,layer,member⟩ := hx
  balance [ha_trans_l, ja_hereditary_l]

/-- 带一个集合参数的可定义性在添入一个可定义元素时保持。 -/
theoremₛ ob_insert_l {p X a Y : M.Domain} (ox : Ob_d p X) (oa : Ob_d p a)
    (add : ∀ t, M.mem t Y ↔ M.mem t X ∨ t = a) : Ob_d p Y := by
  let φ : UnarySchema 2 := { code := closedₛ set! (U X a) ⟪∀ t, t ∈ U ↔ t ∈ X ∨ t = a⟫ }
  refine ob_closed_l hZF p φ envₛ[X,a] (by rowₛ) fun y => ?_
  simp only [schema_eval,φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1]
  exact ⟨fun h => hZF.1.eq_of_same_members y Y fun t => (h t).trans (add t).symm,fun eq => eq.symm ▸ add⟩

theoremₛ od_finite_omega_subset_l {ω E : M.Domain} (hw : M.IsOmega ω)
    (fin : Finite_d I ω E) (sub : M.MemberSubset E ω) : Od_d E := by
  let φ : UnarySchema 1 := { code := closedₛ .imp (Formula.subset .newest (.bound 1)) (ob_m (.bound 1) .newest) }
  let ρ := envₛ[ω]
  have sat X : φ.denote ρ X ↔ (M.MemberSubset X ω → Ob_d ω X) := by
    simp only [schema_eval,φ,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,ob_sat_l]
    rfl
  apply (ob_ordinal_parameter_l hZF (hw.isOrdinal (ZF.modelsKP hZF))).mp
  refine (sat E).mp (ZF.finite_ind_l I hZF hw φ ρ ?_ ?_ E fin) sub
  · exact fun X empty => (sat X).mpr fun _ => ob_ordinal_l hZF ω (Structure.IsOrdinal.of_no_members empty)
  · intro X a Y _ ih add
    apply (sat Y).mpr
    intro hy
    exact ob_insert_l hZF ((sat X).mp ih fun t ht => hy t ((add t).mpr (.inl ht)))
      (ob_ordinal_l hZF ω (hw.members_areOrdinals (ZF.modelsKP hZF) a (hy a ((add a).mpr (.inr rfl))))) add

private theoremₛ lar_ob_reals_l {ω X B p : M.Domain} (hw : M.IsOmega ω) (ox : Ob_d p X)
    (base : ∀ z, M.mem z B ↔ M.mem z X ∧ Fn0_d ω ω z) : Ob_d p B := by
  let φ : UnarySchema 2 := { code := closedₛ set! (B X ω) ⟪∀ z, z ∈ B ↔ z ∈ X ∧ ⌜fn0_m⌝ₚ(ω,ω,z)⟫ }
  have ow := ob_ordinal_l hZF p (hw.isOrdinal (ZF.modelsKP hZF))
  refine ob_closed_l hZF p φ envₛ[X,ω] (by rowₛ) fun Y => ?_
  simp only [schema_eval,φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_conj_iff,fn0_sat_l hZF.1]
  exact ⟨fun h => hZF.1.eq_of_same_members Y B fun z => (h z).trans (base z).symm,fun eq => eq.symm ▸ base⟩

theoremₛ lar_ob_base_l {ω A B S p} (hw : M.IsOmega ω)
    (family : ∀ x, M.mem x B → Fn0_d ω ω x) (ne : ∃ y, M.mem y B)
    (sub : M.MemberSubset A B) (tc : Lar_tc_d A B S) (os : Ob_d p S) : Ob_d p B ∧ Ob_d p A := by
  classical
  have shape := lar_seed_subsets_l (ZF.modelsKP hZF) hw family ne sub tc
  have ob := lar_ob_reals_l hZF hw os shape.1
  refine ⟨ob,?_⟩
  by_cases empty : ∀ u, ¬ M.mem u A
  · exact ob_ordinal_l hZF p (Structure.IsOrdinal.of_no_members empty)
  by_cases same : A = B
  · exact same.symm ▸ ob
  let φ : UnarySchema 2 := { code := closedₛ set! (z S B) ⟪z ∈ S ∧ z ⊆ B ∧
    ¬ (∀ u, u ∉ z) ∧ ¬ (z = B)⟫ }
  refine ob_closed_l hZF p φ envₛ[S,B] (by rowₛ) fun y => ?_
  simp only [schema_eval,φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_subset_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_forall_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1]
  refine ⟨fun ⟨h,k,n,b⟩ => ((shape.2 y h k).resolve_left n).resolve_left b,?_⟩
  rintro rfl
  exact ⟨tc.2.1,sub,empty,same⟩

theoremₛ hp_lar_family_l {ω A B S P} (hw : M.IsOmega ω)
    (family : ∀ x, M.mem x B → Fn0_d ω ω x)
    (sub : M.MemberSubset A B) (tc : Lar_tc_d A B S)
    (params : ∀ y, M.mem y P ↔ M.mem y B ∨ y = A) : Hp_d P S := by
  have ord := hw.isOrdinal (ZF.modelsKP hZF)
  have base : Ob_d P B := lar_ob_reals_l hZF hw (ob_parameter_l hZF P) fun z =>
    ⟨fun h => ⟨(params z).mpr (.inl h),family z h⟩,fun ⟨h,f⟩ =>
      ((params z).mp h).resolve_right fun eq => lar_not_fn_subset_l (ZF.modelsKP hZF) hw family sub (eq ▸ f)⟩
  have real x (hx : M.mem x B) : Hp_d P x := by
    apply ha_of_members_l hZF (op_member_l hZF ((params x).mpr (.inl hx)))
    intro t ht
    balance [ha_kpair_l,ha_ordinal_l,ord.mem] via [(family x hx).1 t ht]
  have hpB := ha_of_members_l hZF (oa_of_ob_l hZF true base) real
  have hpA : Hp_d P A := ha_of_members_l hZF (op_member_l hZF ((params A).mpr (.inr rfl)))
    fun x hx => real x (sub x hx)
  obtain ⟨T,baseTc⟩ := ZF.tc_exists_l I hZF B
  have ht := ha_tc_closed_l hZF hpB baseTc
  have ops : Op_d P S := by
    let φ : UnarySchema 2 := { code := closedₛ lar_tc_m (.bound 1) (.bound 2) .newest }
    have a := ha_oa_l hpA
    have b := ha_oa_l hpB
    refine oa_unique_l hZF true P φ envₛ[A,B] (by rowₛ) fun U => ?_
    simp only [schema_eval,φ,lar_tc_sat_l]
    exact ⟨fun h => lar_tc_unique_l hZF.1 h tc,fun eq => eq.symm ▸ tc⟩
  refine ha_of_members_l hZF ops fun y hy => ?_
  exact ((tc.members_l (ZF.modelsKP hZF) sub baseTc y).mp hy).elim
    (fun h => ha_trans_l ht h) (fun eq => eq.symm ▸ hpA)

/-- 把参数列中出现 A 的位置换成任意固定实数。
异常位置由一个内部有限自然数集记住，它不增加定义参数。 -/
theoremₛ dr_lar_parameters_l {ω A B S x} (hw : M.IsOmega ω)
    (family : ∀ y, M.mem y B → Fn0_d ω ω y) (ne : ∃ y, M.mem y B)
    (sub : M.MemberSubset A B) (tc : Lar_tc_d A B S) (hx : La_d S x) :
    ∃ n s p q, M.mem n ω ∧ Fn0_d n B s ∧ KPair_d M p S s ∧
      M.IsOrdinal q ∧ Ob_eval_d I q p x := by
  classical
  let kp := ZF.modelsKP hZF
  obtainₛ P, params := ⟪B ∪ {A}⟫
  have defined := ha_oa_l (la_hereditary_l hZF (hp_lar_family_l hZF hw family sub tc params) hx)
  obtain ⟨n,g,c,hn,fg,cg,oc⟩ := (op_statement_l hZF hw).mp defined
  have raw := fn0_of_function_l kp fg
  letₛ E := ⟪i ∈ n | Rd_entry_d(i, A, g)⟫
  have en : M.MemberSubset E n := fun i h => ((hE i).mp h).1
  have od := od_finite_omega_subset_l hZF hw (E := E)
    ⟨n,hn,ZF.exists_inclusionInjection hZF I en⟩ (fun i h => hw.transitive kp n hn i (en i h))
  obtain ⟨r,hr⟩ := ne
  obtainₛ (point) s, fs, edge := ⟪i ∈ n ↦ y ∈ B | (i ∈ E ∧ y = r) ∨ (i ∉ E ∧ Rd_entry_d(i, y, g))⟫ using I
  case value =>
    intro i hi
    by_cases he : M.mem i E
    · exact ⟨r,hr,.inl ⟨he,rfl⟩,fun _ h => h.elim (fun h => h.2.symm) (fun h => (h.1 he).elim)⟩
    obtain ⟨y,hy,iy⟩ := raw.2.1 i hi
    have yb := ((params y).mp hy).resolve_right (fun eq => he ((hE i).mpr ⟨hi,eq ▸ iy⟩))
    exact ⟨y,yb,.inr ⟨he,iy⟩,fun z h => h.elim (fun h => (he h.1).elim) (fun h => fg.1.2 i y z iy h.2)⟩
  obtain ⟨p,pair⟩ := (I).total S s
  obtain ⟨os,seq⟩ := ob_pair_components_l hZF p (ob_parameter_l hZF p) pair
  obtain ⟨ob,oa⟩ := lar_ob_base_l hZF hw family ⟨r,hr⟩ sub tc os
  have op := ob_insert_l hZF ob oa params
  have oe := ob_of_od_l hZF p od
  have on' := ob_ordinal_l hZF p (hw.members_areOrdinals kp n hn)
  let φ : UnarySchema 5 := { code := closedₛ set! (t n P E A s) ⟪⌜fn0_m⌝ₚ(n, P, t) ∧
    ∀ i ∈ n, (i ∈ E → ⌜rd_entry_m⌝ₚ(i, A, t)) ∧
      (i ∉ E → ∀ y, ⌜rd_entry_m⌝ₚ(i, y, t) ↔ ⌜rd_entry_m⌝ₚ(i, y, s))⟫ }
  let ρ := envₛ[n,P,E,A,s]
  have eq i (hi : M.mem i n) (he : ¬ M.mem i E) y : Rd_entry_d i y g ↔ Rd_entry_d i y s :=
    ⟨fun h => (edge i y).mpr ⟨hi,.inr ⟨he,h⟩⟩,
     fun h => (((edge i y).mp h).2.resolve_left (fun a => he a.1)).2⟩
  have old : Ob_d p g := by
    refine ob_closed_l hZF p φ ρ (by rowₛ) fun t => ?_
    simp only [schema_eval,φ,Formula.satisfies_conj_iff,fn0_sat_l hZF.1,Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,rd_entry_sat_l hZF.1]
    constructor
    · rintro ⟨ft,read⟩
      apply Fn0_d.ext_l hZF.1 ft raw
      intro i hi
      by_cases he : M.mem i E
      · exact ⟨A,(read i hi).1 he,((hE i).mp he).2⟩
      obtain ⟨y,_,iy⟩ := raw.2.1 i hi
      exact ⟨y,((read i hi).2 he y).mpr ((eq i hi he y).mp iy),iy⟩
    · rintro rfl
      exact ⟨raw,fun i hi => ⟨fun h => ((hE i).mp h).2,eq i hi⟩⟩
  obtain ⟨q,code⟩ := (ob_code_l I hZF).mp (ob_trans_l hZF (ob_pair_l hZF p op old cg) oc)
  exact ⟨n,s,p,q,hn,fn0_of_function_l kp fs,pair,code.elim fun _ h => od_eval_ordinal_l I hZF h.1,code⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
