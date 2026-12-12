import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 带谓词 Σ₁ 图的规范表示与复合 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem spred_unique_l (hE : Extensional M) {c d X A R S : M.Domain}
    (h : Spred_d I c X A R) (g : Spred_d I d X A S) : c = d ∧ R = S := by
  have e := h.1.2.2.1.eq_of_pairMember_iff hE g.1.2.2.1 fun x y => (h.2.2 x y).trans (g.2.2 x y).symm
  subst S
  exact ⟨I.unique h.1.1 g.1.1, rfl⟩

theorem spred_s0_atoms_l (k : M.Models KP) {c d X A R Y B S j x y u v : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (xu : M.PairMember I x u j) (yv : M.PairMember I y v j) :
    M.PairMember I x y R ↔ M.PairMember I u v S := by
  have hx := f.inject.1.input_mem_of_pairMember xu
  have hy := f.inject.1.input_mem_of_pairMember yv
  have hu := f.inject.1.output_mem_of_pairMember xu
  have hv := f.inject.1.output_mem_of_pairMember yv
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨x, hx⟩ (fun _ => ⟨y, hy⟩), fun _ => ⟨x, hx⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨u, hu⟩ (fun _ => ⟨v, hv⟩), fun _ => ⟨u, hu⟩⟩
  have rep : ∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val j := Fin.cases xu (fun _ => yv)
  have mem : M.mem x y ↔ M.mem u v := (pr_mem_sat_l I k sx ρ (.bound 0) (.bound 1)).symm.trans
    ((f.source _ (pr_mem_closed_l _ _ rfl rfl) (.member _ _) ρ η rep).trans
      (pr_mem_sat_l I k sy η (.bound 0) (.bound 1)))
  have diag : M.mem x A ↔ M.mem u B := by
    let p : Formula 1 2 := .mem (.bound 0) (.bound 0)
    have hp : p.FreeClosed := ⟨rfl, rfl⟩
    have t := f.source p hp (.predicate _) ρ η rep
    change Formula.satisfies ρ (.mem (.bound 0) (.bound 0)) ↔ Formula.satisfies η (.mem (.bound 0) (.bound 0)) at t
    rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff] at t
    exact (spred_read_l I k sx x x).1.symm.trans (t.trans (spred_read_l I k sy u u).1)
  have eq : x = y ↔ u = v := ⟨fun e => f.inject.1.1.2 y u v (e ▸ xu) yv,
    fun e => f.inject.2 x y v (e ▸ xu) yv⟩
  rw [sx.2.2, sy.2.2, and_iff_right hx, and_iff_right hy, and_iff_right hu, and_iff_right hv]
  exact or_congr mem (and_congr eq diag)

theorem spred_s1_atoms_l (k : M.Models KP) {c d X A R Y B S j x y u v : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (xu : M.PairMember I x u j) (yv : M.PairMember I y v j) :
    M.PairMember I x y R ↔ M.PairMember I u v S := by balance [spred_s0_atoms_l, f.s0_l]

theorem spred_s1_identity_l (k : M.Models KP) {c X A R : M.Domain}
    (s : Spred_d (kp_pair_l k) c X A R) :
    ∃ f, Spred_s1map_d (kp_pair_l k) c R c R f s.1 s.1 ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ x = y := by
  obtain_dep ⟨f, fn, graph⟩ := fn0_identity_l k X
  refine ⟨f, ⟨⟨fn0_function_l k fn, ?_⟩, ?_⟩, graph⟩
  · intro x y z xz yz
    exact ((graph x z).mp xz).2.trans ((graph y z).mp yz).2.symm
  · intro n p hp _ ρ η rep
    exact Formula.closed_env_l p hp (funext fun i => Subtype.ext ((graph _ _).mp (rep i)).2)

/-- 在传递载体上，背景模型直接读取图所保持的纯隶属有界式。 -/
theorem Spred_s0map_d.base_l (k : M.Models KP) {c d X A R Y B S j : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) {n} {p : Formula 1 n}
    (dp : p.IsDelta0) (cp : p.FreeClosed) (ρ η : Env M n)
    (image : ∀ i, M.PairMember I (ρ.bound i) (η.bound i) j) : Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  obtain_dep ⟨x, hx⟩ := sx.1.2.1
  obtain_dep ⟨y, hy⟩ := sy.1.2.1
  let ρ' : Env (smdl_structure_l I (R := R) sx.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i, f.inject.1.input_mem_of_pairMember (image i)⟩, fun _ => ⟨x, hx⟩⟩
  let η' : Env (smdl_structure_l I (R := S) sy.1.2.1) n :=
    ⟨fun i => ⟨η.bound i, f.inject.1.output_mem_of_pairMember (image i)⟩, fun _ => ⟨y, hy⟩⟩
  exact (Formula.closed_env_l p cp (ρ := ρ) (η := pr_env_l I (hs := sx) ρ') rfl).trans
    ((pr_base_sat_l I k sx tx ρ' p dp).symm.trans
      ((f.source (pr_base_m p) (pr_base_closed_l p cp) (.pure dp) ρ' η' image).trans
        ((pr_base_sat_l I k sy ty η' p dp).trans
          (Formula.closed_env_l p cp (ρ := pr_env_l I (hs := sy) η') (η := η) rfl))))

theorem spred_s1_delta_l (k : M.Models KP) {c d X A R Y B S j : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) {n} {p : Formula 1 n}
    (dp : p.IsDelta0) (cp : p.FreeClosed) (ρ η : Env M n)
    (image : ∀ i, M.PairMember I (ρ.bound i) (η.bound i) j) : Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  balance [Spred_s0map_d.base_l, f.s0_l]

/-- 有界初等图保持一对已在载体中的谓词截面。 -/
theorem Spred_s0map_d.cut_l (k : M.Models KP) {c d X A R Y B S j x u y v : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (xu : M.PairMember I x u j) (yv : M.PairMember I y v j) : Ra_cut_d A x y ↔ Ra_cut_d B u v := by
  let a := (⟨x, f.inject.1.input_mem_of_pairMember xu⟩ : {x // M.mem x X})
  let b := (⟨u, f.inject.1.output_mem_of_pairMember xu⟩ : {x // M.mem x Y})
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases ⟨y, f.inject.1.input_mem_of_pairMember yv⟩ (fun _ => a), fun _ => a⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases ⟨v, f.inject.1.output_mem_of_pairMember yv⟩ (fun _ => b), fun _ => b⟩
  let p : Formula 1 2 := pr_cut_m (.bound 1) .newest
  have h := f.source p (pr_cut_closed_l _ _ rfl rfl) (.cut ..) ρ η (Fin.cases yv (fun _ => xu))
  exact (pr_cut_term_sat_l I k sx tx ρ (.bound 1) .newest).symm.trans
    (h.trans (pr_cut_term_sat_l I k sy ty η (.bound 1) .newest))

/-- 传递载体之间的有界初等图保持实际的包含关系。 -/
theorem Spred_s0map_d.subset_l (k : M.Models KP) {c d X A R Y B S j x u y v : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (xu : M.PairMember I x u j) (yv : M.PairMember I y v j) : M.MemberSubset x y ↔ M.MemberSubset u v := by
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have h := f.base_l I k sx sy tx ty (p := Formula.subset .newest (.bound 1))
    (.atom ..) ((Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩) (ρ x y) (ρ u v) (Fin.cases xu (fun _ => yv))
  exact (Formula.satisfies_subset_iff ..).symm.trans (h.trans (Formula.satisfies_subset_iff ..))

/-- 图搬运 rudimentary 生成规则的实际取值。 -/
theorem Spred_s0map_d.rud_l (k : M.Models KP)
    {c d X A R Y B S j a a' b b' z z' x x' : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (r : Rd_sym)
    (aa : M.PairMember I a a' j) (bb : M.PairMember I b b' j)
    (zz : M.PairMember I z z' j) (xx : M.PairMember I x x' j) :
    Rd_fun_d r a b z x ↔ Rd_fun_d r a' b' z' x' := by
  let ρ (a b z x : M.Domain) : Env M 4 := ⟨fun i => [a,b,z,x].get i, fun _ => x⟩
  let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read a b z x : Formula.satisfies (ρ a b z x) φ ↔ Rd_fun_d r a b z x := rd_graph_sat_l k ..
  have test := f.base_l I k sx sy tx ty (p := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ a b z x) (ρ a' b' z' x') (Fin.cases aa (Fin.cases bb (Fin.cases zz (Fin.cases xx (fun i => i.elim0)))))
  exact (read a b z x).symm.trans (test.trans (read a' b' z' x'))

theorem Spred_s0map_d.transitive_l (k : M.Models KP) {c d X A R Y B S j x y : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (xy : M.PairMember I x y j) :
    M.TransitiveSet x ↔ M.TransitiveSet y := by
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let p := Formula.isTransitive (.newest : Term 1)
  have test := f.base_l I k sx sy tx ty (p := p) (Formula.isTransitive_delta0 _)
    (Formula.isTransitive_freeClosed _ rfl) (ρ x) (ρ y) (fun _ => xy)
  exact (Formula.satisfies_isTransitive_iff ..).symm.trans (test.trans (Formula.satisfies_isTransitive_iff ..))

/-- 有界初等图保持实际分离集的成员方程。 -/
theorem Spred_s0map_d.separates_l (k : M.Models KP) {c d X A R Y B S j U U' D D' : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) {n} (ψ : Delta0UnarySchema n)
    (ρ η : Env M n) (rep : ∀ i, M.PairMember I (ρ.bound i) (η.bound i) j)
    (uu : M.PairMember I U U' j) (dd : M.PairMember I D D' j) :
    (∀ x, M.mem x U ↔ M.mem x D ∧ ψ.toUnarySchema.denote ρ x) ↔
      ∀ x, M.mem x U' ↔ M.mem x D' ∧ ψ.toUnarySchema.denote η x := by
  let σ : Fin (n+1) → Fin (n+2+1) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let ξ (U D : M.Domain) (ρ : Env M n) : Env M (n+2) :=
    ⟨Fin.cases U (Fin.cases D ρ.bound),ρ.free⟩
  let p : Formula 1 (n+2) := .conj (Formula.subset (.bound 0) (.bound 1))
    (Formula.forallMem (.bound 1) (.iff (.mem .newest (.bound 1)) (ψ.code.erase.rename σ)))
  have cp : p.FreeClosed := ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename _ _).mpr ψ.code.closed⟩⟩
  have dp : p.IsDelta0 := .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ψ.delta0.rename_l _)))
  have read U D (ρ : Env M n) : Formula.satisfies (ξ U D ρ) p ↔
      ∀ x, M.mem x U ↔ M.mem x D ∧ ψ.toUnarySchema.denote ρ x := by
    have sat i : Formula.satisfies ((ξ U D ρ).push i) (ψ.code.erase.rename σ) ↔
        ψ.toUnarySchema.denote ρ i := by
      rw [Formula.satisfies_rename,UnarySchema.denote_iff]
      exact Formula.closed_env_l _ ψ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
    simp only [p,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,sat]
    change (M.MemberSubset U D ∧ ∀ i, M.mem i D → (M.mem i U ↔ ψ.toUnarySchema.denote ρ i)) ↔ _
    exact ⟨fun ⟨sub,read⟩ i =>
      ⟨fun hi => ⟨sub i hi,(read i (sub i hi)).mp hi⟩,fun h => (read i h.1).mpr h.2⟩,
      fun read => ⟨fun i hi => ((read i).mp hi).1,fun i hi => (read i).trans (and_iff_right hi)⟩⟩
  exact (read U D ρ).symm.trans ((f.base_l I k sx sy tx ty dp cp (ξ U D ρ) (ξ U' D' η)
    (Fin.cases uu (Fin.cases dd rep))).trans (read U' D' η))

/-- 幂集方程的反例是有界矩阵的一个存在见证，因此 Σ₁ 图搬运内部幂集。 -/
theorem spred_s1_power_l (k : M.Models KP) {c d X A R Y B S j P D Q E : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (pq : M.PairMember I P Q j) (de : M.PairMember I D E j) :
    (∀ z, M.mem z X → (M.mem z P ↔ M.MemberSubset z D)) ↔
      (∀ z, M.mem z Y → (M.mem z Q ↔ M.MemberSubset z E)) := by
  classical
  let q : Formula 1 3 := .neg (.iff (.mem .newest (.bound 1)) (Formula.subset .newest (.bound 2)))
  let p : Formula 1 2 := .existsE (pr_base_m q)
  have dq : q.IsDelta0 := .neg (.iff (.mem ..) (.atom ..))
  have cq : q.FreeClosed := by simp -implicitDefEqProofs [q, Definitional.Formula.FreeClosed]
  have cp : p.FreeClosed := pr_base_closed_l q cq
  have sat {c X A R : M.Domain} (s : Spred_d I c X A R) (tr : M.TransitiveSet X)
      (ρ : Env (smdl_structure_l I (R := R) s.1.2.1) 2) :
      ¬ Formula.satisfies ρ p ↔ ∀ z, M.mem z X →
        (M.mem z (ρ.bound 0).val ↔ M.MemberSubset z (ρ.bound 1).val) := by
    have read (z : {x // M.mem x X}) : Formula.satisfies (ρ.push z) (pr_base_m q) ↔
        ¬ (M.mem z.val (ρ.bound 0).val ↔ M.MemberSubset z.val (ρ.bound 1).val) := by
      rw [pr_base_sat_l I k s tr _ _ dq]
      simp only [q, Formula.satisfies_neg_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_subset_iff]
      rfl
    change ¬ Formula.satisfies ρ (.existsE (pr_base_m q)) ↔ _
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun h z hz => Classical.byContradiction fun no => h ⟨⟨z, hz⟩, (read ⟨z, hz⟩).mpr no⟩,
      fun h ⟨z, hz⟩ => (read z).mp hz (h z.val z.property)⟩
  let x := (⟨P, f.inject.1.input_mem_of_pairMember pq⟩ : {x // M.mem x X})
  let y := (⟨Q, f.inject.1.output_mem_of_pairMember pq⟩ : {y // M.mem y Y})
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    ⟨Fin.cases x (fun _ => ⟨D, f.inject.1.input_mem_of_pairMember de⟩), fun _ => x⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    ⟨Fin.cases y (fun _ => ⟨E, f.inject.1.output_mem_of_pairMember de⟩), fun _ => y⟩
  exact (sat sx tx ρ).symm.trans ((not_congr (f.source p cp (.existsE (.bounded (.pure dq))) ρ η
    (Fin.cases pq (fun _ => de)))).trans (sat sy ty η))

/-- 复合的图按实际中间值读取，公式真值在同一组中间参数上比较。 -/
theorem spred_s1_comp_l (Z : M.Models ZF) {c d e X Y N R S T f g : M.Domain}
    {sx : Smdl_d I c X R} {sy : Smdl_d I d Y S} {sn : Smdl_d I e N T}
    (a : Spred_s1map_d I c R d S f sx sy) (b : Spred_s1map_d I d S e T g sy sn) :
    ∃ j, Spred_s1map_d I c R e T j sx sn ∧
      ∀ x z, M.PairMember I x z j ↔ M.mem x X ∧ ∃ y, M.PairMember I x y f ∧ M.PairMember I y z g := by
  obtain_dep ⟨j, fn, graph⟩ := ZF.exists_compositionFunction Z I a.inject.1 b.inject.1
  refine ⟨j, ⟨⟨fn, ?_⟩, ?_⟩, graph⟩
  · intro x y z xz yz
    obtain_dep ⟨_, u, xu, uz⟩ := (graph x z).mp xz
    obtain_dep ⟨_, v, yv, vz⟩ := (graph y z).mp yz
    exact a.inject.2 x y v (b.inject.2 u v z uz vz ▸ xu) yv
  · intro n p hp dp ρ τ rep
    have ex i := ((graph _ _).mp (rep i)).2
    let y i := Classical.choose (ex i)
    have spec i := Classical.choose_spec (ex i)
    obtain_dep ⟨y₀, hy₀⟩ := sy.2.1
    let η : Env (smdl_structure_l I (R := S) sy.2.1) _ :=
      ⟨fun i => ⟨y i, a.inject.1.output_mem_of_pairMember (spec i).1⟩, fun _ => ⟨y₀, hy₀⟩⟩
    exact (a.source p hp dp ρ η (fun i => (spec i).1)).trans
      (b.source p hp dp η τ (fun i => (spec i).2))

end YesMetaZFC.SetTheory.InnerModel
