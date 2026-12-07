import YesMetaZFC.Model.SetTheory.Internal.FunctionCode
import YesMetaZFC.Model.SetTheory.Source.Theory
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 源中有界关系的实际分离

固定有界原公式先编译为内部程序，再消费源自身的全内部分离模式。
传递性把内部有界真值还原为背景真值，整个构造只需 ZF。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意原公式在源中的相对分离；全部模型内量词保留，尚不作绝对性假设。 -/
theorem sc_separate_relative_l (hZF : M.Models ZF) {ω c X R D}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hn : Nonempty {x : M.Domain // M.mem x X}) {p} (φ : UnarySchema p)
    (ρ : Env (rt_model_l X hn) p) (hD : M.mem D X) :
    ∃ A, M.mem A X ∧ M.MemberSubset A D ∧ ∀ x : (rt_model_l X hn).Domain,
      M.mem x.val A ↔ M.mem x.val D ∧ φ.denote ρ x := by
  obtain_dep ⟨z, hz⟩ := hm.1.2.1
  obtain_dep ⟨e, he⟩ := KP.exists_empty (ZF.modelsKP hZF)
  let ψ := spred_core_l (source_core_l φ.code.erase)
  have closed := spred_core_closed_l (source_core_l φ.code.erase) (source_core_closed_l φ.code.erase φ.code.closed)
  obtain_dep ⟨a, n, F, r, v, hF, hv, hc⟩ := source_compile_l I hZF hω ψ closed
  have hinj : Function.Injective v := fun i j h => Fin.ext (num_injective_l (ZF.modelsKP hZF) (hv i) (h.symm ▸ hv j))
  have hωv i := num_mem_l hZF.1 hω (hv i)
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace hZF I ω X
  obtain_dep ⟨f, hf, hp⟩ := senv_params_l I hZF hE hm.1.2.1 v
    (fun i => ((ρ.push ⟨z, hz⟩).bound i).val) hinj hωv (fun i => ((ρ.push ⟨z, hz⟩).bound i).property)
  have read (x : (rt_model_l X hn).Domain) g (hu : Senv_update_d I f (v 0) x.val g) :
      Ssat_d I X R E F n r g ↔ φ.denote ρ x := by
    have params : ∀ i, M.PairMember I (v i) ((ρ.push x).bound i).val g := Fin.cases
      ((hu.2 (v 0) x.val).mpr (Or.inl ⟨rfl, rfl⟩)) (fun i =>
        (hu.2 (v i.succ) (ρ.bound i).val).mpr (Or.inr ⟨fun h => Fin.succ_ne_zero i (hinj h), hp i.succ⟩))
    exact (hc X R hm.1.2.1 E hE g ((hE g).mpr (hu.function_l I ((hE f).mp hf) (hωv 0) x.property))
      ⟨(ρ.push x).bound, (ρ.push x).free⟩ params).trans
      ((spred_core_sat_l I (ZF.modelsKP hZF) (hm.empty_pred_l I he) hn (source_core_l φ.code.erase) (ρ.push x)).trans
        ((source_core_sat_l φ.code.erase (ρ.push x)).trans (UnarySchema.denote_iff φ ρ x).symm))
  obtain_dep ⟨A, hAX, spec⟩ := theory.separation_l I hX hm E F n r (v 0) f D hE hF.2.1 hF.2.2 (hωv 0) hf hD
  refine ⟨A, hAX, fun x hx => ((spec x).mp hx).1, fun x => (spec x.val).trans (and_congr_right fun _ => ?_)⟩
  refine ⟨fun ⟨g, hu, ht⟩ => (read x g hu).mp ht, fun ht => ?_⟩
  obtain_dep ⟨g, hu, _⟩ := senv_update_exists_l I hZF ((hE f).mp hf) (hωv 0) x.property
  exact ⟨g, hu, (read x g hu).mpr ht⟩

theorem sc_separate_source_l (hZF : M.Models ZF) {ω c X R D}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    {p} (φ : UnarySchema p) (hd : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (ρ : Env M p)
    (hρ : ∀ i, M.mem (ρ.bound i) X) (hD : M.mem D X) :
    ∃ A, M.mem A X ∧ ∀ x, M.mem x A ↔ M.mem x D ∧ φ.denote ρ x := by
  obtain_dep ⟨z, hz⟩ := hm.1.2.1
  let hn : Nonempty {x // M.mem x X} := ⟨⟨z, hz⟩⟩
  let η : Env (rt_model_l X hn) p := ⟨fun i => ⟨ρ.bound i, hρ i⟩, fun _ => ⟨z, hz⟩⟩
  have read x (hx : M.mem x X) : φ.denote η ⟨x, hx⟩ ↔ φ.denote ρ x := by
    apply (UnarySchema.denote_iff φ η ⟨x, hx⟩).trans
    apply (rt_model_delta_l hX hn hd (η.push ⟨x, hx⟩)).trans
    apply Iff.trans _ (UnarySchema.denote_iff φ ρ x).symm
    exact Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
  obtain_dep ⟨A, hA, sub, spec⟩ := sc_separate_relative_l I hZF hω hX hm theory hn φ η hD
  exact ⟨A, hA, fun x => ⟨fun hx =>
    ⟨sub x hx, (read x (hX A hA x hx)).mp ((spec ⟨x, hX A hA x hx⟩).mp hx).2⟩,
    fun ⟨hx, ht⟩ => (spec ⟨x, hX D hD x hx⟩).mpr ⟨hx, (read x (hX D hD x hx)).mpr ht⟩⟩⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 原有界关系在源模型内的统一化

在已有乘积内分离满足关系，再对这一源内关系作有界选择。值域界由调用者
已有的数据给出，不调用无界统一化；函数图的坐标界只需两次并。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem sc_relation_source_l {ω c X R D C} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    {p} (φ : BinarySchema p) (hd : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (ρ : Env M p) (hρ : ∀ i, M.mem (ρ.bound i) X)
    (hD : M.mem D X) (hC : M.mem C X) : ∃ Q, M.mem Q X ∧ M.IsSetRelation I Q ∧
      ∀ x y, Rd_entry_d x y Q ↔ M.mem x D ∧ M.mem y C ∧ φ.denote ρ x y := by
  obtain_dep ⟨P, hPX, product⟩ := (theory.algebra_l _ (ZF.modelsKP hZF) hX hm).product D C hD hC
  let e : Fin (p+2) → Fin (p+5) := Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ))
  let η := (ρ.push D).push C
  let ψ : UnarySchema (p+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (φ.code.erase.rename e))) }
  have point q x y : Formula.satisfies (((η.push q).push x).push y) (φ.code.erase.rename e) ↔ φ.denote ρ x y := by
    rw [BinarySchema.denote_iff]
    exact (Formula.satisfies_rename ..).trans (Formula.closed_env_l φ.code.erase φ.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  have sat q : ψ.denote η q ↔ ∃ x, M.mem x D ∧ ∃ y, M.mem y C ∧ KPair_d M q x y ∧ φ.denote ρ x y := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l hZF.1, point]; rfl
  obtain_dep ⟨Q, hQX, spec⟩ := sc_separate_source_l I hZF hω hX hm theory ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (hd.rename_l e)))) η
    (Fin.cases hC (Fin.cases hD hρ)) hPX
  refine ⟨Q, hQX, fun q hq => ?_, fun x y => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨x, _, y, _, h⟩ := (product q).mp ((spec q).mp hq).1
    exact ⟨x, y, h⟩
  · rintro ⟨q, code, hq⟩
    obtain_dep ⟨a, ha, b, hb, pair, h⟩ := (sat q).mp ((spec q).mp hq).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
    exact ⟨ha, hb, h⟩
  · rintro ⟨hx, hy, hxy⟩
    obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP hZF)).total x y
    exact ⟨q, hq, (spec q).mpr ⟨(product q).mpr ⟨x, hx, y, hy, hq⟩,
      (sat q).mpr ⟨x, hx, y, hy, hq, hxy⟩⟩⟩

/-- 恒等图直接分离于已有乘积，不调用源内选择。 -/
theorem sc_identity_l {ω c X R D : M.Domain} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hD : M.mem D X) : ∃ f, M.mem f X ∧ Fn0_d D D f ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x D ∧ x = y := by
  let φ : BinarySchema 0 := { code := closedₛ Formula.extensionalEq (.bound 1) .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => D⟩
  have eqs x y : φ.denote ρ x y ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq hZF.1 ..
  obtain_dep ⟨f, hf, rel, spec⟩ := sc_relation_source_l hZF hω hX hm theory φ (by
    simp only [schema_read, φ]
    exact .atom ..) ρ (fun i => Fin.elim0 i) hD hD
  have graph x y : Rd_entry_d x y f ↔ M.mem x D ∧ x = y := (spec x y).trans
    ⟨fun h => ⟨h.1, (eqs x y).mp h.2.2⟩, fun ⟨hx, e⟩ => ⟨hx, e ▸ hx, (eqs x y).mpr e⟩⟩
  refine ⟨f, hf, fn0_of_function_l (ZF.modelsKP hZF) ⟨⟨rel, ?_⟩, ?_, ?_⟩, graph⟩
  · exact fun x y z hxy hxz => ((graph x y).mp hxy).2.symm.trans ((graph x z).mp hxz).2
  · exact fun x => ⟨fun hx => ⟨x, (graph x x).mpr ⟨hx, rfl⟩⟩,
      fun ⟨y, h⟩ => ((graph x y).mp h).1⟩
  · exact fun x hx => ⟨x, hx, (graph x x).mpr ⟨hx, rfl⟩⟩

theorem sc_uniform_source_l {ω c X R D C} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    {p} (φ : BinarySchema p) (hd : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase) (ρ : Env M p) (hρ : ∀ i, M.mem (ρ.bound i) X)
    (hD : M.mem D X) (hC : M.mem C X) (ht : ∀ x, M.mem x D → ∃ y, M.mem y C ∧ φ.denote ρ x y) :
    ∃ B, M.mem B X ∧ Fn0_d D C B ∧ ∀ x y, Rd_entry_d x y B → φ.denote ρ x y := by
  obtain_dep ⟨Q, hQ, _, spec⟩ := sc_relation_source_l hZF hω hX hm theory φ hd ρ hρ hD hC
  obtain_dep ⟨B, hB, hf, sub⟩ := (theory.algebra_l _ (ZF.modelsKP hZF) hX hm).choice D C Q hD hC hQ (fun x hx => by
    obtain_dep ⟨y, hy, hxy⟩ := ht x hx
    exact ⟨y, hy, (spec x y).mpr ⟨hx, hy, hxy⟩⟩)
  exact ⟨B, hB, hf, fun x y ⟨q, code, hq⟩ => ((spec x y).mp ⟨q, code, sub q hq⟩).2.2⟩

/-- 两次并给出的坐标界内可以分离精确值域；关系无需单值。 -/
theorem sc_range_source_l {ω c X R F : M.Domain} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hF : M.mem F X) : ∃ C, M.mem C X ∧ M.IsRangeOf I C F := by
  obtain_dep ⟨P, hP, coords⟩ := (theory.algebra_l _ (ZF.modelsKP hZF) hX hm).envelope_l hF
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => P), fun _ => F⟩
  let φ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
  have sat b : φ.denote ρ b ↔ ∃ a, M.mem a P ∧ Rd_entry_d a b F := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hZF.1]; rfl
  obtain_dep ⟨C, hC, spec⟩ := sc_separate_source_l I hZF hω hX hm theory φ
    (by simp only [schema_read, φ]; exact .existsMem _ (rd_entry0_delta_l ..)) ρ (Fin.cases hF (fun _ => hP)) hP
  exact ⟨C, hC, fun b => (spec b).trans ((and_congr_right fun _ => sat b).trans
    ⟨fun ⟨_, a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨(coords a b h).2, a, (coords a b h).1, h⟩⟩)⟩

/-- 每个源对象都有实际源内常值代表，并保留源内值域界。 -/
theorem sc_constant_l {ω c X R D x} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hD : M.mem D X) (hx : M.mem x X) : ∃ g C, M.mem g X ∧ M.mem C X ∧ Fn0_d D C g ∧
      ∀ a y, Rd_entry_d a y g ↔ M.mem a D ∧ y = x := by
  let φ : BinarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have sat a y : φ.denote ρ a y ↔ y = x := readₛ Formula.satisfies_extensionalEq_iff_eq hZF.1 ..
  obtain_dep ⟨C, hC, hc⟩ := (theory.algebra_l _ (ZF.modelsKP hZF) hX hm).pair x x hx hx
  obtain_dep ⟨g, hg, hf, hs⟩ := sc_uniform_source_l hZF hω hX hm theory φ (by
    simp only [schema_read, φ]
    exact .atom _ _ _)
    ρ (fun _ => hx) hD hC (fun a _ => ⟨x, (hc x).mpr (Or.inl rfl), (sat a x).mpr rfl⟩)
  refine_pack ⟨g, C, hg, hC, hf, fun a y => ⟨fun h => ⟨(hf.bound_l h).1, (sat a y).mp (hs a y h)⟩, ?_⟩⟩
  rintro ⟨ha, rfl⟩
  obtain_dep ⟨y, _, hy⟩ := hf.2.1 a ha
  exact (sat a y).mp (hs a y hy) ▸ hy

/-- 已在源中的函数图也有源内值域界，因而属于代码化函数域。 -/
theorem sc_function_domain_l {X D F : M.Domain} (algebra : Sc_algebra_d X)
    (hF : M.mem F X) (hf : Fn0_d D X F) : Sfun_d X D F := by
  obtain_dep ⟨C, hC, bound⟩ := algebra.envelope_l hF
  exact ⟨hF, C, hC, hf.retarget_l (fun a b hab => (bound a b hab).2)⟩

/-- 逐项读取源内函数图的首坐标，再分离出精确的定义域。 -/
theorem sc_function_domain_mem_l {ω c X R A B F : M.Domain} (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hm : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (hF : M.mem F X) (hf : Fn0_d A B F) : M.mem A X := by
  obtain_dep ⟨C, hCX, coords⟩ := (theory.algebra_l _ (ZF.modelsKP hZF) hX hm).envelope_l hF
  have bound a (ha : M.mem a A) : M.mem a C := by
    obtain_dep ⟨b, _, hab⟩ := hf.2.1 a ha
    exact (coords a b hab).1
  let η : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let ψ : UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem .newest
      (Formula.existsMem .newest (kpair0_m (.bound 2) (.bound 3) .newest))) }
  have read a : ψ.denote η a ↔ ∃ p, M.mem p F ∧ ∃ t, M.mem t p ∧ ∃ b, M.mem b t ∧ KPair_d M p a b := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, kpair0_sat_l hZF.1]; rfl
  obtain_dep ⟨D, hDX, spec⟩ := sc_separate_source_l I hZF hω hX hm theory ψ
    (by simp only [schema_read, ψ]; exact .existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) η (fun _ => hF) hCX
  have eq : D = A := hZF.1.eq_of_same_members D A (fun a => by
    rw [spec a, read a]
    refine ⟨fun ⟨_, p, hp, _, _, b, _, hab⟩ => (hf.bound_l ⟨p, hab, hp⟩).1, fun ha => ?_⟩
    obtain_dep ⟨b, _, p, hp, hpf⟩ := hf.2.1 a ha
    obtain_dep ⟨t, ht, hb⟩ := (kpair_union_l M hp b).mpr (Or.inr rfl)
    exact_pack ⟨bound a ha, p, hpf, t, ht, b, hb, hp⟩)
  exact eq ▸ hDX

end YesMetaZFC.SetTheory.Internal
