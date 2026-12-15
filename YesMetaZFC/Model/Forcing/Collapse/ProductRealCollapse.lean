import YesMetaZFC.Model.Forcing.Collapse.ProductCoordinates
import YesMetaZFC.Model.Forcing.Embedding.Rank
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Support
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Names.CheckPools
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.Images.BinaryImage
import YesMetaZFC.Model.Forcing.Ground.ProductProjection
import YesMetaZFC.Model.Forcing.Ground.RealCodeImage
import YesMetaZFC.Model.Forcing.Ground.RealValue
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Ground.RealGround
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 全乘积及稠密任务沿实际初等嵌入运输

条件空间和顺序都用原对象公式表达；运输后的断言量化目标模型的全部条件及集合。
有限任务保留原指定坐标块，稠密性也在目标全乘积中成立。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v

variable {M : SetTheory.Structure.{u}} (hM : M.Models ZF) in
set_predicate Fp_product_formula_d / fp_product_m (ω A P R) in M using (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))), hM, hM.1 satisfies fp_product_formula_l :=
  ⟪(∀ p, p ∈ P ↔ ∃ n ∈ ω, fp_at_sat_l(ω, A, n, p)) ∧ (∀ p q, entry_sat_l(p, q, R) ↔ p ∈ P ∧ q ∈ P ∧
    fp_le_sat_l(p, q))⟫

variable {M : SetTheory.Structure.{u}} (hM : M.Models ZF) in
set_predicate Fp_prefix_formula_d / fp_prefix_m (ω A n C S) in M using (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))), hM, hM.1 satisfies fp_prefix_formula_l :=
  ⟪(∀ p, p ∈ C ↔ fp_at_sat_l(ω, A, n, p)) ∧ (∀ p q, entry_sat_l(p, q, S) ↔ p ∈ C ∧ q ∈ C ∧ fp_le_sat_l(p, q))⟫

theoremₛ fp_prefix_sat_l {M : Structure.{u}} (hM : M.Models ZF) {d} (ρ : Env M d) (ω A n C S : Term d) :
    Formula.satisfies ρ (fp_prefix_m ω A n C S) ↔
      Fp_prefix_d hM (ω.eval ρ) (A.eval ρ) (n.eval ρ) (C.eval ρ) (S.eval ρ) := by
  let I := kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))
  simp only [fp_prefix_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fp_at_sat_l I hM.1,fp_le_sat_l I,
    entry_sat_l M hM.1,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨s,r⟩ => ⟨s,r⟩,fun h => ⟨h.conditions,h.order⟩⟩

theoremₛ fp_product_sat_l .. (hM) (ρ) (ω A P R : Term d) :
    Formula.satisfies ρ (fp_product_m ω A P R) ↔ Fp_product_d hM (ω.eval ρ) (A.eval ρ) (P.eval ρ) (R.eval ρ) := by
  let I := kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))
  simp only [fp_product_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,
    fp_at_sat_l I hM.1,fp_le_sat_l I,entry_sat_l M hM.1,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨s,r⟩ => ⟨s,r⟩,fun h => ⟨h.conditions,h.order⟩⟩

variable {N : Structure.{u}} {M : Structure.{v}} (hN : N.Models ZF) (hM : M.Models ZF)
  (e : N.Domain → M.Domain) (elem : Pe_d e)
local_alias "I" => kpair_interpretation_l N (And.left hN) (KP.exists_pair (ZF.modelsKP hN))
local_alias "J" => kpair_interpretation_l M (And.left hM) (KP.exists_pair (ZF.modelsKP hM))
include elem

private theoremₛ pe_lift_l {k} (ρ : Env N k) (φ : Formula 1 k) (hφ : φ.FreeClosed)
    {P Q : Prop} (src : P → Formula.satisfies ρ φ)
    (dst : Formula.satisfies (image_env_l e ρ) φ → Q) (h : P) : Q :=
  dst ((elem φ hφ ρ).mp (src h))

theoremₛ fp_at_image_l {ω A n p} (h : Fp_at_d I ω A n p) :
    Fp_at_d J (e ω) (e A) (e n) (e p) :=
  pe_lift_l e elem ⟨fun i => [ω,A,n,p].get i,fun _ => p⟩
    (fp_at_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (fp_at_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (fp_at_sat_l I hN.1 _ _ _ _ _).mpr (fp_at_sat_l J hM.1 _ _ _ _ _).mp h

theoremₛ fp_prefix_image_l {ω A n C S} (h : Fp_prefix_d hN ω A n C S) :
    Fp_prefix_d hM (e ω) (e A) (e n) (e C) (e S) :=
  pe_lift_l e elem ⟨fun i => [ω,A,n,C,S].get i,fun _ => S⟩
    (fp_prefix_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (fp_prefix_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (fp_prefix_sat_l hN _ _ _ _ _ _).mpr (fp_prefix_sat_l hM _ _ _ _ _ _).mp h

theoremₛ fp_product_image_l {ω A P R} (h : Fp_product_d hN ω A P R) :
    Fp_product_d hM (e ω) (e A) (e P) (e R) :=
  pe_lift_l e elem ⟨fun i => [ω,A,P,R].get i,fun _ => P⟩
    (fp_product_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (fp_product_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (fp_product_sat_l hN _ _ _ _ _).mpr (fp_product_sat_l hM _ _ _ _ _).mp h

theoremₛ fp_dense_image_l (hEN : Extensional N) (hEM : Extensional M) {P R D}
    (dense : Dense_set_d N P R P D) :
    Dense_set_d M (e P) (e R) (e P) (e D) :=
  pe_lift_l e elem ⟨fun i => [P,R,D].get i,fun _ => P⟩
    (dense_set_m (.bound 0) (.bound 1) (.bound 0) (.bound 2))
    (dense_set_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (dense_set_sat_l N hEN _ _ _ _ _).mpr (dense_set_sat_l M hEM _ _ _ _ _).mp dense

end YesMetaZFC.Model.Forcing.Internal

/-! ## 唯一的有限前缀及其最大条件

顺序同时保存实际关系性，以排除非有序对杂项。条件域、关系和最大条件
均由 ω、字母表及长度唯一决定，可直接用于内部替代。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ fp_le_antisymm_l (J : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {p q} (fp : M.IsSetFunction J p) (fq : M.IsSetFunction J q)
    (pq : Fp_le_d J p q) (qp : Fp_le_d J q p) : p = q := by
  have entries {p q} (fp : M.IsSetFunction J p) (pq : Fp_le_d J p q) (qp : Fp_le_d J q p)
      {i s} (edge : M.PairMember J i s p) : M.PairMember J i s q := by
    obtain_dep ⟨t,it,st⟩ := qp i s edge
    obtain_dep ⟨u,iu,tu⟩ := pq i t it
    have same : s = t := hE.eq_of_same_members s t fun v => ⟨st v,fun hv => fp.2 i u s iu edge ▸ tu v hv⟩
    exact same.symm ▸ it
  exact fp.1.eq_of_pairMember_iff hE fq.1 (fun i s => ⟨entries fp pq qp,entries fq qp pq⟩)

structure Fp_stage_d (ω A n C S b : M.Domain) : Prop where
  stage : Fp_prefix_d hZF ω A n C S
  relation : M.IsSetRelation I S
  member : M.mem b C
  top : ∀ p, M.mem p C → Entry_d M p b S

theoremₛ Fp_product_d.stage_l {ω A P R n U} (product : Fp_product_d hZF ω A P R)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (fa : M.IsSetFunctionFromTo I A ω U) :
    ∃ C S b, Fp_stage_d hZF ω A n C S b := by
  obtain_dep ⟨C,T,stage⟩ := product.prefix_l hZF hn
  letₛ S := ⟪p, q ∈ C | Fp_le_d(p, q)⟫ using I with rel, entries
  have new : Fp_prefix_d hZF ω A n C S := ⟨stage.conditions,entries⟩
  balance via [new.top_l hZF hw hn fa, rel.1]

theoremₛ Fp_stage_d.unique_l {ω A n C S b D T d}
    (h : Fp_stage_d hZF ω A n C S b) (k : Fp_stage_d hZF ω A n D T d) : C = D ∧ S = T ∧ b = d := by
  have ec := hZF.1.eq_of_same_members C D (fun p => (h.stage.conditions p).trans (k.stage.conditions p).symm)
  subst D
  have es := h.relation.eq_of_pairMember_iff hZF.1 k.relation (fun p q => (h.stage.order p q).trans (k.stage.order p q).symm)
  subst T
  exact ⟨rfl,rfl,fp_le_antisymm_l I hZF.1 ((h.stage.conditions b).mp h.member).function
    ((k.stage.conditions d).mp k.member).function ((h.stage.order b d).mp (k.top b h.member)).2.2
    ((h.stage.order d b).mp (h.top d k.member)).2.2⟩

set_predicate Fp_stage_formula_d / fp_stage_m (ω A n C S b) in M using hZF, I, hZF.1 satisfies fp_stage_formula_l :=
  ⟪fp_prefix_sat_l(ω, A, n, C, S) ∧ Formula.satisfies_isRelation_iff(S) ∧ b ∈ C ∧
    (∀ p ∈ C, entry_sat_l(p, b, S))⟫

theoremₛ fp_stage_sat_l {d} (ρ : Env M d) (ω A n C S b : Term d) :
    Formula.satisfies ρ (fp_stage_m ω A n C S b) ↔
      Fp_stage_d hZF (ω.eval ρ) (A.eval ρ) (n.eval ρ) (C.eval ρ) (S.eval ρ) (b.eval ρ) := by
  simp only [fp_stage_m,Formula.satisfies_conj_iff,fp_prefix_sat_l hZF,Formula.satisfies_isRelation_iff I,
    Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,entry_sat_l M hZF.1,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.stage,h.relation,h.member,h.top⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 保持长度的全乘积作用在每个有限前缀上的真实限制

限制图是原模型集合；最大条件由偏序反对称性固定。名字作用的限制由
恒等图与复合律证明，因而同一全乘积作用固定各前缀的规范实数名字。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

structure Fp_aut_d (P R F : M.Domain) : Prop where
  aut : Aut_d M P R P F
  lengths : ∀ n p q, Entry_d M p q F → (M.IsDomainOf I n p ↔ M.IsDomainOf I n q)

noncomputable def Fp_tail_d (n P R F : M.Domain) : Prop := Fp_aut_d I P R F ∧
  ∀ p q, Entry_d M p q F → ∀ i, M.mem i n → ∀ s, Entry_d M i s p ↔ Entry_d M i s q

variable (hZF : M.Models ZF)
local_alias "J" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
include hZF

theoremₛ nmap_restriction_l {C F G s t}
    (entries : ∀ p q, Entry_d M p q G ↔ M.mem p C ∧ Entry_d M p q F) (ns : Name_d M C s) :
    Nmap_d M F s t ↔ Nmap_d M G s t := by
  obtain_dep ⟨K,_,id⟩ := aut_id_l hZF C C C
  have comp p q : Entry_d M p q G ↔ ∃ a, Entry_d M p a K ∧ Entry_d M a q F := by
    rw [entries]
    exact ⟨fun ⟨hp,pq⟩ => ⟨p,(id p p).mpr ⟨hp,rfl⟩,pq⟩,
      fun ⟨a,pa,aq⟩ => ⟨((id p a).mp pa).1,((id p a).mp pa).2 ▸ aq⟩⟩
  have forward := fun {u} (su : Nmap_d M F s u) => nmap_comp_l hZF comp (nmap_identity_l hZF id ns) su
  refine ⟨forward,fun st => ?_⟩
  obtain_dep ⟨u,su⟩ := nmap_exists_l M hZF F s
  exact nmap_unique_l M hZF.1 (check_ind_l M hZF) G s u t (forward su) st ▸ su

theoremₛ Fp_aut_d.restrict_l {ω A P R F n C S b}
    (product : Fp_product_d hZF ω A P R) (stage : Fp_stage_d hZF ω A n C S b)
    (hn : M.mem n ω) (h : Fp_aut_d J P R F) :
    ∃ G, Aut_d M C S C G ∧ Entry_d M b b G ∧
      (∀ p q, Entry_d M p q G ↔ M.mem p C ∧ Entry_d M p q F) ∧
      ∀ s t, Name_d M C s → (Nmap_d M F s t ↔ Nmap_d M G s t) := by
  have section₀ := stage.stage.product_read_l hZF product hn
  have preserve {p q} (pq : Entry_d M p q F) : M.mem p C ↔ M.mem q C :=
    (section₀.1 p).trans ((and_congr ⟨fun _ => (h.aut.domain p q pq).2,fun _ => (h.aut.domain p q pq).1⟩
      (h.lengths n p q pq)).trans (section₀.1 q).symm)
  letₛ G := ⟪p, q ∈ C | Entry_d(p, q, F)⟫ using J with rel, graph
  have edges p q : Entry_d M p q G ↔ M.mem p C ∧ Entry_d M p q F := (graph p q).trans
    ⟨fun ⟨hp,_,pq⟩ => ⟨hp,pq⟩,fun ⟨hp,pq⟩ => ⟨hp,(preserve pq).mp hp,pq⟩⟩
  have irrefl {x} (hx : M.mem x C) (eq : x = C) : False := KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hx)
  have aut : Aut_d M C S C G := by
    refine_pack ⟨rel.1,fun p q pq => let ⟨hp,pq⟩ := (edges p q).mp pq; ⟨hp,(preserve pq).mp hp⟩,?_,?_,?_,?_,?_,?_⟩
    · intro p hp; obtain_dep ⟨q,pq⟩ := h.aut.total p ((section₀.1 p).mp hp).1; exact ⟨q,(edges p q).mpr ⟨hp,pq⟩⟩
    · intro q hq; obtain_dep ⟨p,pq⟩ := h.aut.onto q ((section₀.1 q).mp hq).1; exact ⟨p,(edges p q).mpr ⟨(preserve pq).mpr hq,pq⟩⟩
    · exact fun p q r pq pr => h.aut.functional p q r ((edges p q).mp pq).2 ((edges p r).mp pr).2
    · exact fun p q r pr qr => h.aut.injective p q r ((edges p r).mp pr).2 ((edges q r).mp qr).2
    · intro p q s t ps qt
      obtain_dep ⟨hp,ps⟩ := (edges p s).mp ps
      obtain_dep ⟨hq,qt⟩ := (edges q t).mp qt
      rw [section₀.2 p q,section₀.2 s t]
      exact and_congr (iff_of_true hp ((preserve ps).mp hp))
        (and_congr (iff_of_true hq ((preserve qt).mp hq)) (h.aut.order p q s t ps qt))
    · intro p q pq; obtain_dep ⟨hp,pq⟩ := (edges p q).mp pq; exact iff_of_false (irrefl hp) (irrefl ((preserve pq).mp hp))
  obtain_dep ⟨b',bb'⟩ := aut.total b stage.member
  have top p (hp : M.mem p C) : Entry_d M p b' S := by
    obtain_dep ⟨q,qp⟩ := aut.onto p hp
    balance [Iff.mp, aut.order, stage.top, (aut.domain q p qp).1]
  have hb' := (aut.domain b b' bb').2
  have eq := fp_le_antisymm_l J hZF.1 ((stage.stage.conditions b').mp hb').function
    ((stage.stage.conditions b).mp stage.member).function
    ((stage.stage.order b' b).mp (stage.top b' hb')).2.2 ((stage.stage.order b b').mp (top b stage.member)).2.2
  exact ⟨G,aut,eq ▸ bb',edges,fun s t ns => nmap_restriction_l hZF edges ns⟩

theoremₛ Fp_aut_d.real_name_fixed_l {ω A P R F n C S b r}
    (product stage hn h) (name : Rn_d J C S b ω r) : Nmap_d M F r r := by
  obtain_dep ⟨G,aut,fixed,_,restrict⟩ := h.restrict_l hZF product stage hn
  obtain_dep ⟨D,t,W,data⟩ := name
  balance [Iff.mpr, restrict, data.name, data.aut_fixed_l]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 全部有限前缀实数并的规范名字及其尾部不变性

每个内部自然数的条件域、顺序、最大条件和实数名字均唯一，原模型替代
收集整族并取并。不变性量化所有保持长度的实际乘积自同构。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

set_predicate Rp_part_d / rp_part_m (ω A n r) in M using hZF, I, hZF.1 :=
  ⟪∃ C S b, fp_stage_sat_l(ω, A, n, C, S, b) ∧ rn_sat_l(C, S, b, ω, r)⟫


theoremₛ Rp_part_d.unique_l {ω A n r s} (h : Rp_part_d hZF ω A n r) (k : Rp_part_d hZF ω A n s) : r = s := by
  obtain_dep ⟨C,S,b,stage,name⟩ := h
  obtain_dep ⟨D,T,d,stage',name'⟩ := k
  obtain_dep ⟨ec,es,eb⟩ := stage.unique_l hZF stage'
  subst D T d
  balance [name.unique_l]

structure Rp_name_d (ω A P r : M.Domain) : Prop where
  name : Name_d M P r
  members : ∀ v, M.mem v r ↔ ∃ n s, M.mem n ω ∧ Rp_part_d hZF ω A n s ∧ M.mem v s

set_predicate Rp_name_formula_d / rp_name_m (ω A P r) in M using hZF, hZF.1 satisfies rp_name_formula_l :=
  ⟪name_sat_l(P, r) ∧ (∀ v, v ∈ r ↔ ∃ n s, n ∈ ω ∧ rp_part_sat_l(ω, A, n, s) ∧ v ∈ s)⟫

theoremₛ rp_name_sat_l {d} (ρ : Env M d) (ω A P r : Term d) :
    Formula.satisfies ρ (rp_name_m ω A P r) ↔
      Rp_name_d hZF (ω.eval ρ) (A.eval ρ) (P.eval ρ) (r.eval ρ) := by
  simp only [rp_name_m,Formula.satisfies_conj_iff,name_sat_l M hZF.1,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,rp_part_sat_l hZF,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨h.name,h.members⟩⟩

theoremₛ Rp_name_d.unique_l {ω A P r s} (h : Rp_name_d hZF ω A P r) (k : Rp_name_d hZF ω A P s) : r = s :=
  hZF.1.eq_of_same_members r s (fun v => (h.members v).trans (k.members v).symm)

theoremₛ name_conditions_mono_l {C P t} (sub : M.MemberSubset C P) (nt : Name_d M C t) : Name_d M P t := by
  obtain_dep ⟨S,ht,supp⟩ := nt
  refine ⟨S,ht,fun s hs v hv => ?_⟩
  obtain_dep ⟨a,p,pair,ha,hp⟩ := supp s hs v hv
  exact ⟨a,p,pair,ha,sub p hp⟩

/-- 规范阶段名字的实际整列函数图及完整值域，供并名字和逐阶段求值共用。 -/
theoremₛ rp_parts_l {ω A P R U} (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω U) (product : Fp_product_d hZF ω A P R) :
    ∃ D F, M.IsSetFunctionFromTo I F ω D ∧
      (∀ n s, Entry_d M n s F ↔ M.mem n ω ∧ Rp_part_d hZF ω A n s) ∧
      ∀ s, M.mem s D ↔ ∃ n, M.mem n ω ∧ Rp_part_d hZF ω A n s := by
  have total n (hn : M.mem n ω) : ∃ s, Rp_part_d hZF ω A n s := by
    obtain_dep ⟨C,S,b,stage⟩ := product.stage_l hZF hw hn fa
    obtain_dep ⟨s,name⟩ := rn_exists_l hZF stage.member
    exact ⟨s,⟨C,S,b,stage,name⟩⟩
  have unique n (_ : M.mem n ω) r s (hr : Rp_part_d hZF ω A n r) (hs : Rp_part_d hZF ω A n s) :
      r = s := hr.unique_l hZF hs
  letₛ (via [total,unique]) D := ⟪n ∈ ω ↦ s | Rp_part_d(ω, A, n, s)⟫ using I
  letₛ F := ⟪n ∈ ω ↦ s ∈ D | Rp_part_d(ω, A, n, s)⟫ using I with fn, entries
  case bound => exact fun n s hn hs => (hD s).mpr ⟨n,hn,hs⟩
  exact ⟨D,F,fn,entries,hD⟩

theoremₛ rp_name_exists_l .. (hw fa product) :
    ∃ r, Rp_name_d hZF ω A P r := by
  obtain_dep ⟨D,_,_,_,range⟩ := rp_parts_l hZF hw fa product
  letₛ r := ⟪⋃D⟫
  have members v : M.mem v r ↔ ∃ n s, M.mem n ω ∧ Rp_part_d hZF ω A n s ∧ M.mem v s := by
    constructor
    · intro hv
      obtain_dep ⟨s,hs,vs⟩ := (hr v).mp hv
      balance via [range]
    · rintro ⟨n,s,hn,ns,vs⟩
      exact (hr v).mpr ⟨s,(range s).mpr ⟨n,hn,ns⟩,vs⟩
  refine ⟨r,?_,members⟩
  apply (name_unfold_l M (name_ops_l M hZF) P r).mpr
  intro v hv
  obtain_dep ⟨n,s,hn,⟨C,S,b,stage,⟨D,t,W,data⟩⟩,vs⟩ := (members v).mp hv
  have sub : M.MemberSubset C P := fun q hq => ((stage.stage.product_read_l hZF product hn).1 q).mp hq |>.1
  obtain_dep ⟨a,p,pair,hp,na⟩ := (name_unfold_l M (name_ops_l M hZF) C s).mp data.name v vs
  exact ⟨a,p,pair,sub p hp,name_conditions_mono_l sub na⟩

theoremₛ Rp_name_d.aut_fixed_l {ω A P R r F} (h product) (aut : Fp_aut_d I P R F) : Nmap_d M F r r := by
  obtain_dep ⟨r',image⟩ := nmap_exists_l M hZF F r
  have fixed {n s} (hn : M.mem n ω) (part : Rp_part_d hZF ω A n s) : Nmap_d M F s s := by
    balance [aut.real_name_fixed_l] via [part]
  have eq : r' = r := hZF.1.eq_of_same_members r' r (fun v => by
    rw [nmap_mem_l M hZF.1 (check_ind_l M hZF) image]
    constructor
    · rintro ⟨a,p,c,q,⟨u,pair,hu⟩,ac,pq,vpair⟩
      obtain_dep ⟨n,s,hn,part,us⟩ := (h.members u).mp hu
      exact (h.members v).mpr ⟨n,s,hn,part,
        (nmap_mem_l M hZF.1 (check_ind_l M hZF) (fixed hn part) v).mpr ⟨a,p,c,q,⟨u,pair,us⟩,ac,pq,vpair⟩⟩
    · intro hv
      obtain_dep ⟨n,s,hn,part,vs⟩ := (h.members v).mp hv
      obtain_dep ⟨a,p,c,q,⟨u,pair,us⟩,ac,pq,vpair⟩ := (nmap_mem_l M hZF.1 (check_ind_l M hZF) (fixed hn part) v).mp vs
      exact_pack ⟨a,p,c,q,⟨u,pair,(h.members u).mpr ⟨n,s,hn,part,us⟩⟩,ac,pq,vpair⟩)
  exact eq ▸ image

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原有限前缀到全乘积的规范正则包含

包含图在条件上就是恒等。约减为原条件的有限限制；替换前缀产生共同加强。
泛型回拉是同一全乘积滤子的限制，名字因而保留原对象。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

/-- 集合成员排除自反相等。 -/
private theoremₛ fp_ne_l (hZF : M.Models ZF) {p B : M.Domain} (hp : M.mem p B) : p ≠ B :=
  fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) B (eq ▸ hp)

/-- 沿包含于指定前缀的限制把加强关系向后传输。 -/
private theoremₛ fp_cut_le_l {n a x p} (dom : ∀ i s, Entry_d M i s p → M.mem i n)
    (cut : M.IsRestrictionOf I a x n) (le : Fp_le_d I x p) : Fp_le_d I a p := by
  intro i s is
  obtain_dep ⟨t,it,st⟩ := le i s is
  exact ⟨t,(cut.2 i t).mpr ⟨dom i s is,it⟩,st⟩

/-- 恒等图上的正则嵌入自动把前缀泛型拉回自身并保持名字求值。 -/
private theoremₛ fp_id_pull_extension_l {C S P R Γ} {H G : M.Domain → Prop}
    (O : Cond_order_d M C S C) (L : Cond_order_d M P R P)
    (reg : Reg_map_d M C S C P R P Γ)
    (entries : ∀ p q, Entry_d M p q Γ ↔ M.mem p C ∧ q = p)
    (pull : Pull_generic_d M Γ G = H) (generic : Generic_d M P R P G) (inh : ∃ p, H p) :
    let D := extension_l M hZF C S C H
    let E := extension_l M hZF P R P G
    ∃ e : D.Domain → E.Domain,
      (∀ a t, Qval_d M C S C H t a → Qval_d M P R P G t (e a)) ∧
      (∀ a y, E.mem y (e a) ↔ ∃ b, D.mem b a ∧ e b = y) ∧
      Function.Injective e := by
  have lifted := stage_extension_l O L hZF reg generic (pull.symm ▸ inh)
  rw [pull] at lifted
  obtain_dep ⟨e,values,full,inj⟩ := lifted
  exact ⟨e,fun a t ta => values a t t ta (nmap_identity_l hZF entries (qval_name_l ta)),full,inj⟩

/-- 由恒等自同构图 `Γ` 共享构造正则映射 `Reg_map_d`，仅留容许性与稠密提升两条核验。 -/
private theoremₛ fp_id_reg_map_l (hZF : M.Models ZF) {C S D T Γ}
    (entries : ∀ p q, Entry_d M p q Γ ↔ M.mem p C ∧ q = p)
    (sub : ∀ {p}, M.mem p C → M.mem p D)
    (order : ∀ {p q}, M.mem p C → M.mem q C → Entry_d M p q S → Entry_d M p q T)
    (compat : ∀ {p q}, M.mem p C → M.mem q C → Cmp_d M D T D p q →
      ∃ r, Below_d M C S C r p ∧ Entry_d M r q S)
    (dense : ∀ {x p}, M.mem x D → M.mem p C → Entry_d M x p T →
      ∃ r, M.mem r C ∧ r ≠ C ∧ ∀ {q}, M.mem q C → Entry_d M q r S →
        ∃ s, Below_d M D T D s x ∧ Entry_d M s q T) :
    Reg_map_d M C S C D T D Γ := by
  refine ⟨fun p hp _ => ⟨p,(entries p p).mpr ⟨hp,rfl⟩⟩,?_,?_,?_,?_⟩
  · intro p q pq
    obtain_dep ⟨hp,rfl⟩ := (entries p q).mp pq
    exact ⟨hp,fp_ne_l hZF hp,sub hp,fp_ne_l hZF (sub hp)⟩
  · intro p q x y px qy pq
    obtain_dep ⟨hp,rfl⟩ := (entries p x).mp px
    obtain_dep ⟨hq,rfl⟩ := (entries q y).mp qy
    exact order hp hq pq
  · intro p q x y px qy cmp
    obtain_dep ⟨hp,rfl⟩ := (entries p x).mp px
    obtain_dep ⟨hq,rfl⟩ := (entries q y).mp qy
    exact compat hp hq cmp
  · intro x hx _ p y py xy
    obtain_dep ⟨hp,rfl⟩ := (entries p y).mp py
    obtain_dep ⟨r,hr,hrc,rest⟩ := dense hx hp xy
    refine ⟨r,hr,hrc,fun q z qz qr => ?_⟩
    obtain_dep ⟨hq,rfl⟩ := (entries q z).mp qz
    exact rest hq qr

/-- 成员满单射嵌入保持 `Fn0_d` 实数函数。 -/
private theoremₛ fp_fn0_image_l {D E : Structure.{u}} (hD : D.Models ZF) (hE : E.Models ZF)
    {e : D.Domain → E.Domain} (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ b, D.mem b a ∧ e b = y)
    {ν x : D.Domain} (fn : SetTheory.InnerModel.Fn0_d ν ν x) :
    SetTheory.InnerModel.Fn0_d (e ν) (e ν) (e x) :=
  SetTheory.InnerModel.fn0_of_function_l (ZF.modelsKP hE)
    (image_function_l e inj full (SetTheory.InnerModel.fn0_function_l (ZF.modelsKP hD) fn))

theoremₛ Fp_prefix_d.regular_l {ω A n C S P R}
    (stage : Fp_prefix_d hZF ω A n C S) (product : Fp_product_d hZF ω A P R) (hn : M.mem n ω) :
    ∃ Γ, Reg_map_d M C S C P R P Γ ∧ ∀ p q, Entry_d M p q Γ ↔ M.mem p C ∧ q = p := by
  obtain_dep ⟨Γ,_,entries⟩ := aut_id_l hZF C S C
  have section₀ := stage.product_read_l hZF product hn
  have sub {p} (hp : M.mem p C) : M.mem p P := ((section₀.1 p).mp hp).1
  refine ⟨Γ,fp_id_reg_map_l hZF entries sub (fun hp hq pq => (product.order _ _).mpr ⟨sub hp,sub hq,((stage.order _ _).mp pq).2.2⟩)
    (fun {p q} hp hq ⟨z,zp,zq⟩ => ?_) (fun {x p} hx hp xy => ?_),entries⟩
  · obtain_dep ⟨m,_,fz⟩ := (product.conditions z).mp zp.1
    have fp := (stage.conditions p).mp hp
    have lp := ((product.order z p).mp zp.2.2).2.2
    obtain_dep ⟨r,cut,fr⟩ := fz.restrict_l hZF (lp.domain_l I fz fp)
    have hr := (stage.conditions r).mpr fr
    exact ⟨r,⟨hr,fp_ne_l hZF hr,(stage.order r p).mpr ⟨hr,hp,fp_cut_le_l hZF (fun _ _ h => (fp.domain _).mpr ⟨_,h⟩) cut lp⟩⟩,
      (stage.order r q).mpr ⟨hr,hq,fp_cut_le_l hZF (fun _ _ h => (((stage.conditions q).mp hq).domain _).mpr ⟨_,h⟩)
        cut ((product.order z q).mp zq).2.2⟩⟩
  · obtain_dep ⟨m,hm,fx⟩ := (product.conditions x).mp hx
    have fp := (stage.conditions p).mp hp
    have nm := ((product.order x p).mp xy).2.2.domain_l I fx fp
    obtain_dep ⟨r,cut,fr⟩ := fx.restrict_l hZF nm
    have hr := (stage.conditions r).mpr fr
    refine ⟨r,hr,fp_ne_l hZF hr,fun {q} hq qr => ?_⟩
    obtain_dep ⟨s,fs,_,sq,graph⟩ := fx.splice_l hZF ((stage.conditions q).mp hq) nm
    have sx := fp_splice_lower_l hZF cut ((stage.order q r).mp qr).2.2 graph
    have hs := (product.conditions s).mpr ⟨m,hm,fs⟩
    exact ⟨s,⟨hs,fp_ne_l hZF hs,(product.order s x).mpr ⟨hs,hx,sx⟩⟩,(product.order s q).mpr ⟨hs,sub hq,sq⟩⟩

theoremₛ Fp_prefix_d.extension_l {ω A n C S P R U}
    (stage product)
    (hw : M.IsOmega ω) (hn) (fa : M.IsSetFunctionFromTo I A ω U)
    {G} (generic : Generic_d M P R P G) :
    let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
    let E := extension_l M hZF C S C H
    let D := extension_l M hZF P R P G
    Generic_d M C S C H ∧ ∃ e : E.Domain → D.Domain,
      Function.Injective e ∧ (∀ a y, D.mem y (e a) ↔ ∃ b, E.mem b a ∧ e b = y) ∧
      (∀ a t, Qval_d M C S C H t a → Qval_d M P R P G t (e a)) ∧
      ∀ x a, Gval_d M C S C H x a → Gval_d M P R P G x (e a) := by
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  have sub {p} (hp : M.mem p C) := ((stage.product_read_l hZF product hn).1 p).mp hp |>.1
  have projected : Fp_project_d I C G = H := funext fun p => propext
    ⟨fun ⟨hp,q,hq,qp⟩ => ⟨hp,generic.upward q p hq (sub hp)
      ((product.order q p).mpr ⟨(generic.proper q hq).1,sub hp,qp⟩)⟩,
      fun ⟨hp,hg⟩ => ⟨hp,p,hg,Fp_le_d.refl_l I p⟩⟩
  have small : Generic_d M C S C H := projected ▸ product.project_generic_l hZF hw hn fa stage generic
  obtain_dep ⟨Γ,reg,entries⟩ := stage.regular_l hZF product hn
  have pull : Pull_generic_d M Γ G = H := funext fun p => propext
    ⟨fun ⟨q,pq,hq⟩ => ⟨((entries p q).mp pq).1,((entries p q).mp pq).2 ▸ hq⟩,
      fun ⟨hp,hg⟩ => ⟨p,(entries p p).mpr ⟨hp,rfl⟩,hg⟩⟩
  obtain_dep ⟨e,keep,full,inj⟩ :=
    fp_id_pull_extension_l hZF (stage.order_l hZF) (product.order_l hZF) reg entries pull generic small.inhabited
  exact ⟨small,e,inj,full,keep,fun _ _ ⟨b,t,hb,check,ta⟩ => ⟨b,t,hb.2,check,keep _ t ta⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限前缀名字补长而解释值不变

将能补到指定长度的标签替换为该长度的全部向下加强；无此加强的标签保留。
该关系在每个原条件以下预稠密，故名字的全乘积解释不变；原闭支撑
只含短标签，所以变换后的名字确实只使用指定较长前缀的条件。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

private theoremₛ fp_longer_l {ω A P R m D T W r}
    (hw : M.IsOmega ω) (hm : M.mem m ω) (fa : M.IsSetFunctionFromTo I A ω W)
    (product : Fp_product_d hZF ω A P R) (stage : Fp_prefix_d hZF ω A m D T) (hr : M.mem r P) :
    ∃ s q, M.mem s P ∧ Fp_le_d I s r ∧ M.mem q D ∧ M.IsRestrictionOf I q s m := by
  obtain_dep ⟨k,hk,fr⟩ := (product.conditions r).mp hr
  have cutStep (sub : M.MemberSubset m k) :
      ∃ s q, M.mem s P ∧ Fp_le_d I s r ∧ M.mem q D ∧ M.IsRestrictionOf I q s m := by
    obtain_dep ⟨q,cut,fq⟩ := fr.restrict_l hZF sub
    exact_pack ⟨r,q,hr,Fp_le_d.refl_l I r,(stage.conditions q).mpr fq,cut⟩
  rcases (hw.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare m hm k hk with eq | mk | km
  · exact cutStep (fun i hi => (eq i).mp hi)
  · exact cutStep ((hw.members_areOrdinals (ZF.modelsKP hZF) k hk).transitive m mk)
  · obtain_dep ⟨s,fs,_,sr⟩ := fr.pad_l hZF hw hm fa ((hw.members_areOrdinals (ZF.modelsKP hZF) m hm).transitive k km)
    exact_pack ⟨s,s,(product.conditions s).mpr ⟨m,hm,fs⟩,sr,(stage.conditions s).mpr fs,
      fs.function.1,fun i a => ⟨fun ia => ⟨(fs.domain i).mpr ⟨a,ia⟩,ia⟩,And.right⟩⟩

theoremₛ Fp_prefix_d.name_extend_l {ω A P R W n m C S D T τ : M.Domain} {G : M.Domain → Prop}
    (hw) (hn : M.mem n ω) (hm fa product) (stage : Fp_prefix_d hZF ω A n C S)
    (later : Fp_prefix_d hZF ω A m D T) (sub : M.MemberSubset n m)
    (generic : Generic_d M P R P G) (name : Name_d M C τ)
    {y : (Model.Forcing.Internal.extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G τ y) :
    ∃ σ, Name_d M D σ ∧ Qval_d M P R P G σ y := by
  have O := product.order_l hZF
  have cP : M.MemberSubset C P := fun p hp => ((stage.product_read_l hZF product hn).1 p).mp hp |>.1
  have dP : M.MemberSubset D P := fun p hp => ((later.product_read_l hZF product hm).1 p).mp hp |>.1
  letₛ Γ := ⟪p, q ∈ P | (q ∈ D ∧ Entry_d(q, p, R)) ∨ (¬ (∃ s ∈ D, Entry_d(s, p, R))) ∧ q = p⟫ using I with relΓ, read
  have bound p q (pq : Entry_d M p q Γ) : M.mem p P ∧ Below_d M P R P q p := by
    obtain_dep ⟨hp,hq,case⟩ := (read p q).mp pq
    exact ⟨hp,hq,fp_ne_l hZF hq,case.elim And.right (fun h => h.2.symm ▸ O.refl p hp)⟩
  have dense p (hp : M.mem p P) (_ : p ≠ P) r (rp : Below_d M P R P r p) :
      ∃ q s, Entry_d M p q Γ ∧ Below_d M P R P s r ∧ Entry_d M s q R := by
    classical
    by_cases short : ∃ q, M.mem q D ∧ Entry_d M q p R
    · obtain_dep ⟨q₀,hq₀,q₀p⟩ := short
      obtain_dep ⟨k,_,fp⟩ := (product.conditions p).mp hp
      have km := ((product.order q₀ p).mp q₀p).2.2.domain_l I ((later.conditions q₀).mp hq₀) fp
      obtain_dep ⟨s,q,hs,sr,hq,cut⟩ := fp_longer_l hZF hw hm fa product later rp.1
      have sp := sr.trans_l I ((product.order r p).mp rp.2.2).2.2
      have qp := fp_cut_le_l hZF (fun i a ia => km i ((fp.domain i).mpr ⟨a,ia⟩)) cut sp
      have qpR := (product.order q p).mpr ⟨dP q hq,hp,qp⟩
      have sq : Fp_le_d I s q := fun i a ia => ⟨a,((cut.2 i a).mp ia).2,fun _ h => h⟩
      exact ⟨q,s,(read p q).mpr ⟨hp,dP q hq,Or.inl ⟨hq,qpR⟩⟩,
        ⟨hs,fp_ne_l hZF hs,(product.order s r).mpr ⟨hs,rp.1,sr⟩⟩,(product.order s q).mpr ⟨hs,dP q hq,sq⟩⟩
    · exact ⟨p,r,(read p p).mpr ⟨hp,hp,Or.inr ⟨short,rfl⟩⟩,below_refl_l O rp.1 rp.2.1,rp.2.2⟩
  have labels p q (hp : M.mem p C) (pq : Entry_d M p q Γ) : M.mem q D := by
    obtain_dep ⟨q₀,fq₀,_,q₀p⟩ := ((stage.conditions p).mp hp).pad_l hZF hw hm fa sub
    have hq₀ := (later.conditions q₀).mpr fq₀
    have edge := (product.order q₀ p).mpr ⟨dP q₀ hq₀,cP p hp,q₀p⟩
    exact ((read p q).mp pq).2.2.elim And.left (fun h => (h.1 ⟨q₀,hq₀,edge⟩).elim)
  obtain ⟨σ,map⟩ := nmap_exists_l M hZF Γ τ
  have targetName := nmap_support_name_l hZF labels name map
  obtain_dep ⟨z,targetValue⟩ := name_value_l (R := R) (z := P) (U := G) (name_conditions_mono_l dP targetName)
  obtain_dep ⟨p,gp⟩ := generic.inhabited
  have forced := nmap_refine_force_l O hZF bound dense (name_conditions_mono_l cP name) map (generic.proper p gp).1
  have eq : y = z := (qval_eq_l O hZF generic value targetValue).mp ⟨p,gp,forced⟩
  exact ⟨σ,targetName,eq.symm ▸ targetValue⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原有限前缀实数并名字属于同一低秩层

在实际秩模型内一次收集全部检查基点的名字库。检查名字绝对性和秩层的
子集闭包把每个背景候选名字回收，故原实数并名字包含于一个低秩乘积。
不要求力迫关系在秩模型与背景之间绝对，也不假定名字已经具有秩界。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Rp_name_d.rank_mem_l {c X S δ ω A P R σ}
    (source : Smem_d I c X S) (rank : V_d I δ X) (limit : M.IsLimitOrdinal δ)
    (native : (smdl_structure_l I (R := S) source.1.2.1).Models ZF)
    (hω : M.mem ω X) (hP : M.mem P X)
    (product : Fp_product_d hZF ω A P R) (name : Rp_name_d hZF ω A P σ) : M.mem σ X := by
  let N := smdl_structure_l I (R := S) source.1.2.1
  let J := kp_pair_l (ZF.modelsKP native)
  have trans := v_transitive_l I rank
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I source trans
  have member {a b : N.Domain} : M.mem a.val b.val ↔ N.mem a b :=
    image_member_l (M := N) (N := M) Subtype.val inj full
  let ω₀ : N.Domain := ⟨ω,hω⟩
  let P₀ : N.Domain := ⟨P,hP⟩
  letₛ D₀ := ⟪ω₀ × ω₀⟫ using J with square
  have square' := image_product_l (hEN := hZF.1) (hPN := KP.exists_pair (ZF.modelsKP hZF)) Subtype.val inj full square
  obtain_dep ⟨U,pools⟩ := ck_pools_l native P₀ D₀
  letₛ B := ⟪U.val × P⟫ using I with rectangle
  apply v_subset_mem_l I rank (ZF.v_product_mem_l I hZF rank limit U.property hP rectangle)
  intro v hv
  obtain_dep ⟨n,t,hn,⟨C,T,b,stage,real⟩,vt⟩ := (name.members v).mp hv
  obtain_dep ⟨D,w,Q,data⟩ := real
  have sameD : D = D₀.val := hZF.1.eq_of_same_members _ _ (fun x => (data.product x).trans (square' x).symm)
  have sub : M.MemberSubset C P := fun q hq =>
    (product.conditions q).mpr ⟨n,hn,(stage.stage.conditions q).mp hq⟩
  obtain_dep ⟨a,p,pair,_,_⟩ := (name_unfold_l M (name_ops_l M hZF) C t).mp data.name v vt
  obtain_dep ⟨ha,hp,_⟩ := (data.entries a p).mp ⟨v,pair,vt⟩
  have hb := sub b stage.member
  let b₀ : N.Domain := ⟨b,trans P hP b hb⟩
  have hb₀ : N.mem b₀ P₀ := member.mp hb
  have bound : Ck_bound_d P b D₀.val a := by
    intro q hq
    obtain_dep ⟨s,p,d,pair,hp,hd,check⟩ := (data.pool a).mp ha q hq
    exact_pack ⟨s,p,d,pair,sub p hp,sameD ▸ hd,check⟩
  obtain_dep ⟨V,pool⟩ := ck_pool_exists_l native hb₀ D₀
  have pool' := Smem_d.check_pool_l hZF source trans rank native pool
  have haV : M.mem a V.val := (pool' a).mpr bound
  let a₀ : N.Domain := ⟨a,trans V.val V.property a haV⟩
  have nativeBound : Ck_bound_d P₀ b₀ D₀ a₀ :=
    (image_ck_bound_l native hZF Subtype.val inj full).mpr bound
  have haU : M.mem a U.val := member.mpr ((pools a₀).mpr ⟨b₀,hb₀,nativeBound⟩)
  exact (rectangle v).mpr ⟨a,haU,p,sub p hp,pair⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范实数并名字恰解释为全部有限前缀扩张的实数

同一个前缀名字在两侧解释，由规范正则包含给出的成员满嵌入逐名字对应。
因此下述并集既不漏掉前缀实数，也不额外加入整个全乘积扩张的新实数。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

noncomputable def Rp_value_d (ω A P R : M.Domain) (G : M.Domain → Prop)
    (x : (extension_l M hZF P R P G).Domain) : Prop :=
  ∃ n C S b, M.mem n ω ∧ Fp_stage_d hZF ω A n C S b ∧
    let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
    let E := extension_l M hZF C S C H
    ∃ j : M.Domain → E.Domain, (∀ a, Gval_d M C S C H a (j a)) ∧
      ∃ τ y, Qval_d M C S C H τ y ∧ Qval_d M P R P G τ x ∧ Fn0_d (j ω) (j ω) y

theoremₛ Rp_name_d.value_l {ω A P R U r} (h : Rp_name_d hZF ω A P r)
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I A ω U) (product : Fp_product_d hZF ω A P R)
    {G} (generic : Generic_d M P R P G) :
    ∃ Z : (extension_l M hZF P R P G).Domain, Qval_d M P R P G r Z ∧
      ∀ x, x ∈ Z ↔ Rp_value_d hZF ω A P R G x := by
  let D := extension_l M hZF P R P G
  have O := product.order_l hZF
  obtain_dep ⟨Z,value⟩ := name_value_l (R := R) (z := P) (U := G) h.name
  have topMem {n C S b} {H : M.Domain → Prop} (stage : Fp_stage_d hZF ω A n C S b)
      (small : Generic_d M C S C H) : H b := by
    obtain_dep ⟨q,hq⟩ := small.inhabited
    exact small.upward q b hq stage.member (stage.top q (small.proper q hq).1)
  refine ⟨Z,value,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨τ,p,⟨v,pair,vr⟩,hp,τx⟩ := (qval_mem_l O hZF generic value).mp hx
    obtain_dep ⟨n,s,hn,⟨C,S,b,stage,⟨D₀,t,W,data⟩⟩,vs⟩ := (h.members v).mp vr
    obtain_dep ⟨small,e,_,full,keep,_⟩ := stage.stage.extension_l hZF product hw hn fa generic
    obtain_dep ⟨j,ground,Y,sy,reals⟩ := data.value_l hZF (stage.stage.order_l hZF) small (topMem stage small)
    obtain_dep ⟨y,hy,eq⟩ := (full Y x).mp ((qval_mem_l O hZF generic (keep Y s sy)).mpr ⟨τ,p,⟨v,pair,vs⟩,hp,τx⟩)
    obtain_dep ⟨u,_,uy⟩ := value_name_l y
    exact_pack ⟨n,C,S,b,hn,stage,j,ground,u,y,uy,eq ▸ keep y u uy,(reals y).mp hy⟩
  · rintro ⟨n,C,S,b,hn,stage,j,ground,τ,y,τy,τx,fy⟩
    obtain_dep ⟨s,D₀,t,W,data⟩ := rn_exists_l hZF stage.member (R := S) (ω := ω)
    obtain_dep ⟨small,e,_,full,keep,_⟩ := stage.stage.extension_l hZF product hw hn fa generic
    obtain_dep ⟨j₀,ground₀,Y,sy,reals⟩ := data.value_l hZF (stage.stage.order_l hZF) small (topMem stage small)
    have eqω := (ground ω).unique_l (stage.stage.order_l hZF) hZF small (ground₀ ω)
    have xY : D.mem x (e Y) := qval_unique_l (keep y τ τy) τx ▸ (full Y (e y)).mpr ⟨y,(reals y).mpr (eqω ▸ fy),rfl⟩
    obtain_dep ⟨u,p,⟨v,pair,vs⟩,hp,ux⟩ := (qval_mem_l O hZF generic (keep Y s sy)).mp xY
    exact (qval_mem_l O hZF generic value).mpr ⟨u,p,
      ⟨v,pair,(h.members v).mpr ⟨n,s,hn,⟨C,S,b,stage,D₀,t,W,data⟩,vs⟩⟩,hp,ux⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原地实数、前缀呈示实数与查询实数的统一二值编码

在零前缀取检查名字把每个原地实数送入 R*；任意前缀呈示与规范前缀之间的恒等正则比较
将旧实数与二值编码同时送入全扩张，不另外更换泛型或实数族。 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Rp_name_d.ground_real_l {ω A P R W σ x : M.Domain}
    (name : Rp_name_d hZF ω A P σ) (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d hZF ω A P R)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (j : M.Domain → (extension_l M hZF P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (j a))
    {Z : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G σ Z)
    (real : Fn0_d ω ω x) : (extension_l M hZF P R P G).mem (j x) Z := by
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  obtain_dep ⟨C,S,b,stage⟩ := product.stage_l hZF hw hn fa
  have small := (stage.stage.extension_l hZF product hw hn fa generic).1
  obtain_dep ⟨p,hp⟩ := small.inhabited
  obtain_dep ⟨k,checks,full,inj⟩ := check_map_l (stage.stage.order_l hZF) hZF small hp
  have base a := (gval_check_map_l (stage.stage.order_l hZF) hZF small hp k checks a (k a)).mpr rfl
  obtain_dep ⟨τ,check,_,_⟩ := zf_check_l M hZF hp.1 x
  obtain_dep ⟨l,checks',_,_⟩ := check_map_l (product.order_l hZF) hZF generic hp.2
  have eq : l x = j x := (gval_check_map_l (product.order_l hZF) hZF generic hp.2 l checks' x (l x)).mpr rfl
    |>.unique_l (product.order_l hZF) hZF generic (ground x)
  have fn := fp_fn0_image_l hZF (preserves_zf_l (stage.stage.order_l hZF) hZF small) inj full real
  have old : Rp_value_d hZF ω A P R G (j x) :=
    ⟨n,C,S,b,hn,stage,k,base,τ,k x,checks x τ check,eq ▸ checks' x τ check,fn⟩
  obtain_dep ⟨Z',value',members⟩ := name.value_l hZF hw fa product generic
  exact qval_unique_l value' value ▸ (members (j x)).mpr old

theoremₛ Fp_prefix_d.real_value_l {ω A P R U n C S τ : M.Domain}
    (stage : Fp_prefix_d hZF ω A n C S) (hw : M.IsOmega ω) (hn : M.mem n ω)
    (fa : M.IsSetFunctionFromTo I A ω U) (product : Fp_product_d hZF ω A P R)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (j : M.Domain → (Model.Forcing.Internal.extension_l M hZF C S C (fun p => M.mem p C ∧ G p)).Domain)
    (ground : ∀ a, Gval_d M C S C (fun p => M.mem p C ∧ G p) a (j a))
    {y : (Model.Forcing.Internal.extension_l M hZF C S C (fun p => M.mem p C ∧ G p)).Domain}
    {x : (Model.Forcing.Internal.extension_l M hZF P R P G).Domain}
    (value : Qval_d M C S C (fun p => M.mem p C ∧ G p) τ y)
    (target : Qval_d M P R P G τ x) (fn : Fn0_d (j ω) (j ω) y) :
    Rp_value_d hZF ω A P R G x := by
  obtain_dep ⟨D,T,b,canonical⟩ := product.stage_l hZF hw hn fa
  have eq : D = C := hZF.1.eq_of_same_members D C
    (fun p => (canonical.stage.conditions p).trans (stage.conditions p).symm)
  subst D
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  have O := stage.order_l hZF
  have L := canonical.stage.order_l hZF
  have order p q : Entry_d M p q S ↔ Entry_d M p q T := (stage.order p q).trans (canonical.stage.order p q).symm
  obtain_dep ⟨Γ,_,entries⟩ := aut_id_l hZF C S C
  have reg : Reg_map_d M C S C C T C Γ := fp_id_reg_map_l hZF entries id (fun _ _ => (order _ _).mp)
    (fun _ _ ⟨z,zp,zq⟩ => ⟨z,⟨zp.1,zp.2.1,(order z _).mpr zp.2.2⟩,(order z _).mpr zq⟩)
    (fun hx _ _ => ⟨_,hx,fp_ne_l hZF hx,fun {q} hq qx => ⟨q,⟨hq,fp_ne_l hZF hq,(order q _).mp qx⟩,L.refl q hq⟩⟩)
  have small := (canonical.stage.extension_l hZF product hw hn fa generic).1
  have pull : Pull_generic_d M Γ H = H := funext fun p => propext
    ⟨fun ⟨q,pq,hq⟩ => ((entries p q).mp pq).2 ▸ hq,fun hp => ⟨p,(entries p p).mpr ⟨hp.1,rfl⟩,hp⟩⟩
  obtain_dep ⟨e,keep,full,inj⟩ := fp_id_pull_extension_l hZF O L reg entries pull small small.inhabited
  have ground' a : Gval_d M C T C H a (e (j a)) := by
    obtain_dep ⟨p,t,hp,check,val⟩ := ground a
    exact ⟨p,t,hp,check,keep (j a) t val⟩
  have old := preserves_zf_l O hZF (stage.extension_l hZF product hw hn fa generic).1
  have new := preserves_zf_l L hZF small
  exact_pack ⟨n,C,T,b,hn,canonical,e ∘ j,ground',τ,e y,keep y τ value,target,fp_fn0_image_l old new inj full fn⟩

theoremₛ Rp_value_d.function_l ..
    (hw) (fa : M.IsSetFunctionFromTo I A ω U) (product)
    {G} (generic)
    (j : M.Domain → (extension_l M hZF P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (j a))
    {x} (real : Rp_value_d hZF ω A P R G x) :
    Fn0_d (j ω) (j ω) x := by
  obtain_dep ⟨n,C,S,b,hn,stage,k,ground₀,τ,y,value,target,fn⟩ := real
  obtain_dep ⟨small,e,inj,full,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have commute a : e (k a) = j a := (base a (k a) (ground₀ a)).unique_l (product.order_l hZF) hZF generic (ground a)
  have eq : e y = x := qval_unique_l (keep y τ value) target
  simpa only [commute,eq] using fp_fn0_image_l (preserves_zf_l (stage.stage.order_l hZF) hZF small)
    (preserves_zf_l (product.order_l hZF) hZF generic) inj full fn

/-- 每个有限阶段实数的实际二值编码仍位于同一阶段，且两张名字在全扩张中
分别解释为原点及其编码。这里只消费原泛型，不另换扩张。 -/
theoremₛ Rp_value_d.binary_l {ω A P R W}
    (hw) (fa : M.IsSetFunctionFromTo I A ω W) (product)
    {G} (generic) (j ground)
    {x} (real : Rp_value_d hZF ω A P R G x) :
    let E := extension_l M hZF P R P G
    let hE := preserves_zf_l (product.order_l hZF) hZF generic
    ∃ b : E.Domain, Rp_value_d hZF ω A P R G b ∧ Bc_binary_d (j ω) b ∧
      Bc_read_d (kp_pair_l (ZF.modelsKP hE)) (j ω) b x ∧
      ∃ n C S τ σ, M.mem n ω ∧ Fp_prefix_d hZF ω A n C S ∧ Name_d M C τ ∧ Name_d M C σ ∧
        Qval_d M P R P G τ x ∧ Qval_d M P R P G σ b := by
  dsimp only
  obtain_dep ⟨n,C,S,o,hn,stage,k,ground₀,τ,y,value,target,fn⟩ := real
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  let D := extension_l M hZF C S C H
  let E := extension_l M hZF P R P G
  obtain_dep ⟨small,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have hD : D.Models ZF := preserves_zf_l (stage.stage.order_l hZF) hZF small
  have hE : E.Models ZF := preserves_zf_l (product.order_l hZF) hZF generic
  have commute a : e (k a) = j a := (base a (k a) (ground₀ a)).unique_l (product.order_l hZF) hZF generic (ground a)
  have same : e y = x := qval_unique_l (keep y τ value) target
  obtain_dep ⟨p,hp⟩ := small.inhabited
  obtain_dep ⟨k₀,checks,full,inj⟩ := check_map_l (stage.stage.order_l hZF) hZF small hp
  have eqw : k₀ ω = k ω := (gval_check_map_l (stage.stage.order_l hZF) hZF small hp k₀ checks ω (k₀ ω)).mpr rfl
    |>.unique_l (stage.stage.order_l hZF) hZF small (ground₀ ω)
  have omega : D.IsOmega (k ω) := eqw ▸ image_omega_kp_l k₀ inj full hZF (ZF.modelsKP hD) hw
  obtain_dep ⟨b,binary,read⟩ := bc_encode_l hD omega fn
  obtain_dep ⟨σ,ns,val⟩ := value_name_l b
  have targetBinary : Bc_binary_d (j ω) (e b) := by
    simpa only [commute] using (bc_binary_image_l e ei ef hD.1 hE.1).mp binary
  have targetRead : Bc_read_d (kp_pair_l (ZF.modelsKP hE)) (j ω) (e b) x := by
    simpa only [commute,same] using (bc_read_image_l e ei ef hD hE (omega.isOrdinal (ZF.modelsKP hD))).mp read
  exact_pack ⟨e b,⟨n,C,S,o,hn,stage,k,ground₀,σ,b,val,keep b σ val,binary.1⟩,
    targetBinary,targetRead,n,C,S,τ,σ,hn,stage.stage,qval_name_l value,ns,target,keep b σ val⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范前缀实数并与背景函数图及查询编码的统一对应

有限前缀的原名字经同一正则包含进入全扩张，完整函数图与二值编码均沿原泛型保持；
反向从规范名字成员与背景证书恢复同一原泛型中的实数及在背景坍塌中的精确像。 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (hM : M.Models ZF) {c X R : M.Domain}
  (source : Smem_d (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))) c X R) (trans : M.TransitiveSet X)
  (native : (smdl_structure_l (kpair_interpretation_l M hM.1 (KP.exists_pair (ZF.modelsKP hM))) (R := R) source.1.2.1).Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "N" => smdl_structure_l I (R := R) (And.left (And.right (And.left source)))

/-- 背景实数由某一实际有限前缀中的原函数名字解释。 -/
noncomputable def Rp_bg_d (ω A T : (N).Domain) (H x : M.Domain) : Prop :=
  Fn0_d ω.val ω.val x ∧ ∃ n C S E : (N).Domain, ∃ K : M.Domain,
    (N).mem n ω ∧ Fp_prefix_d native ω A n C S ∧
      Fp_filter_project_d C.val T.val H K ∧ Fn_bg_d X C.val S.val C.val ω.val E.val K x

include trans in
theoremₛ rp_background_l {ω A P T U : (N).Domain} {H : M.Domain}
    (hw : (N).IsOmega ω) (fa : (N).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) A ω U)
    (product : Fp_product_d native ω A P T) (generic : Gset_d P.val T.val P.val X H) :
    let G : (N).Domain → Prop := fun p => M.mem p.val H
    let E := extension_l N native P T P G
    ∃ j : (N).Domain → E.Domain, (∀ a, Gval_d N P T P G a (j a)) ∧
      (∀ y, Rp_value_d native ω A P T G y → Fn0_d (j ω) (j ω) y ∧
        ∃ x, (Rp_bg_d hM source native ω A T H x ∧ Fn_read_d Subtype.val j y x) ∧
          ∀ z, (Rp_bg_d hM source native ω A T H z ∧ Fn_read_d Subtype.val j y z) → z = x) ∧
      ∀ x, Rp_bg_d hM source native ω A T H x →
        ∃ y, (Rp_value_d native ω A P T G y ∧ Fn_read_d Subtype.val j y x) ∧
          ∀ z, (Rp_value_d native ω A P T G z ∧ Fn_read_d Subtype.val j z x) → z = y := by
  let G : (N).Domain → Prop := fun p => M.mem p.val H
  let E := extension_l N native P T P G
  have O := product.order_l native
  obtain_dep ⟨sub,g⟩ := (source.generic_code_l I hM.1 trans (ZF.modelsKP native) P T P H).mp generic
  have hE := preserves_zf_l O native g
  have ni : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I source trans
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨j,checks,jf,_⟩ := check_map_l O native g hp
  have ground a := (gval_check_map_l O native g hp j checks a (j a)).mpr rfl
  -- 背景投影集合与原泛型的前缀限制是同一个滤子。
  have project {n C S : (N).Domain} {K : M.Domain} (hn : (N).mem n ω)
      (stage : Fp_prefix_d native ω A n C S) (projection : Fp_filter_project_d C.val T.val H K) :
      (fun p : (N).Domain => M.mem p.val K) = (fun p => (N).mem p C ∧ G p) := by
    funext p
    apply propext
    rw [Smem_d.project_filter_read_l hM source trans native product stage hn sub projection p]
    refine ⟨fun ⟨hc,q,hq,le⟩ => ?_,fun ⟨hc,hg⟩ => ⟨hc,p,hg,Fp_le_d.refl_l (kp_pair_l (ZF.modelsKP native)) p⟩⟩
    have hp := ((stage.product_read_l native product hn).1 p).mp hc |>.1
    exact ⟨hc,g.upward q p hq hp ((product.order q p).mpr ⟨(g.proper q hq).1,hp,le⟩)⟩
  have moveRead {C S} {H : (N).Domain → Prop} (O₀ : Cond_order_d N C S C)
      (small : Generic_d N C S C H) {e : (extension_l N native C S C H).Domain → E.Domain}
      (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ b, (extension_l N native C S C H).mem b a ∧ e b = y)
      {k} (baseE : ∀ a x, Gval_d N C S C H a x → Gval_d N P T P G a (e x))
      (base : ∀ a, Gval_d N C S C H a (k a)) {y x} (read : Fn_read_d Subtype.val k y x) :
      Fn_read_d Subtype.val j (e y) x :=
    (congrArg (fun f => Fn_read_d (Subtype.val : (N).Domain → M.Domain) f (e y) x)
      (funext fun a => (baseE a (k a) (base a)).unique_l O native g (ground a))).mp
      (read.image_l (KP.exists_pair (ZF.modelsKP (preserves_zf_l O₀ native small))) hE.1 e ei ef)
  -- 名字值的每个成员先在原前缀读取，再沿同一包含送入全扩张。
  have forward (y : E.Domain) (real : Rp_value_d native ω A P T G y) :
      ∃ x, Rp_bg_d hM source native ω A T H x ∧ Fn_read_d Subtype.val j y x := by
    obtain_dep ⟨n,C,S,b,hn,stage,k,base,τ,z,value,target,fn⟩ := real
    obtain_dep ⟨K,projection,gK⟩ := Smem_d.product_project_l hM source trans native hw hn fa product stage.stage generic
    have all := real_values_background_l hM source trans native (ω := ω) (stage.stage.order_l native) gK
    dsimp only at all
    rw [project hn stage.stage projection] at all
    obtain_dep ⟨k₀,base₀,values⟩ := all
    obtain_dep ⟨small,e,ei,ef,keep,baseE⟩ := stage.stage.extension_l native product hw hn fa g
    have eqk : k₀ = k := funext fun a => (base₀ a).unique_l (stage.stage.order_l native) native small (base a)
    subst k₀
    obtain_dep ⟨x,fx,code,read⟩ := values z fn
    have eq : e z = y := qval_unique_l (keep z τ value) target
    exact ⟨x,⟨fx,n,C,S,ω,K,hn,stage.stage,projection,code⟩,
      eq ▸ moveRead (stage.stage.order_l native) small ei ef baseE base read⟩
  -- 反向保留背景证书中的原名字；顺序规范化不更换滤子或函数图。
  have backward (x : M.Domain) (real : Rp_bg_d hM source native ω A T H x) :
      ∃ y, Rp_value_d native ω A P T G y ∧ Fn_read_d Subtype.val j y x := by
    obtain_dep ⟨fx,n,C,S,D,K,hn,stage,projection,code⟩ := real
    have old := (fn_bg_read_l I hM.1 source trans native.1 C S C ω D K x).mp code
    rw [project hn stage projection] at old
    obtain_dep ⟨small,e,ei,ef,keep,baseE⟩ := stage.extension_l native product hw hn fa g
    obtain_dep ⟨τ,k,y,value,base,fn,read⟩ := old.real_value_l (ZF.modelsKP hM) native Subtype.val ni nf
      (stage.order_l native) small fx
    exact ⟨e y,stage.real_value_l native hw hn fa product g k base value (keep y τ value) fn,
      moveRead (stage.order_l native) small ei ef baseE base read⟩
  refine ⟨j,ground,?_,?_⟩
  · intro y real
    obtain_dep ⟨x,fx,read⟩ := forward y real
    refine ⟨real.function_l native hw fa product g j ground,x,⟨fx,read⟩,fun z hz => ?_⟩
    exact hz.2.unique_l (ZF.modelsKP hM) read (fn0_function_l (ZF.modelsKP hM) hz.1.1).1.1
      (fn0_function_l (ZF.modelsKP hM) fx.1).1.1
  · intro x real
    obtain_dep ⟨y,fy,read⟩ := backward x real
    refine ⟨y,⟨fy,read⟩,fun z hz => ?_⟩
    exact hz.2.value_unique_l hE.1 ni jf
      (hz.1.function_l native hw fa product g j ground) (fy.function_l native hw fa product g j ground) read

include trans in
theoremₛ Rp_bg_d.binary_l {ω A P T U : (N).Domain} {H x : M.Domain}
    (hw) (fa : (N).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) A ω U) (product generic)
    (real : Rp_bg_d hM source native ω A T H x) :
    let G : (N).Domain → Prop := fun p => M.mem p.val H
    let E := extension_l N native P T P G
    let g := ((source.generic_code_l I hM.1 trans (ZF.modelsKP native) P T P H).mp generic).2
    let hE := preserves_zf_l (product.order_l native) native g
    ∃ b, Rp_bg_d hM source native ω A T H b ∧ Bc_binary_d ω.val b ∧ Bc_read_d I ω.val b x ∧
      ∃ j : (N).Domain → E.Domain, (∀ a, Gval_d N P T P G a (j a)) ∧ ∃ y z : E.Domain,
        Rp_value_d native ω A P T G y ∧ Rp_value_d native ω A P T G z ∧
        Fn_read_d Subtype.val j y x ∧ Fn_read_d Subtype.val j z b ∧ Bc_binary_d (j ω) z ∧
        Bc_read_d (kp_pair_l (ZF.modelsKP hE)) (j ω) z y ∧
        ∃ n C S τ σ : (N).Domain, (N).mem n ω ∧ Fp_prefix_d native ω A n C S ∧
          Name_d N C τ ∧ Name_d N C σ ∧ Qval_d N P T P G τ y ∧ Qval_d N P T P G σ z := by
  dsimp only
  let G : (N).Domain → Prop := fun p => M.mem p.val H
  let E := extension_l N native P T P G
  have g := ((source.generic_code_l I hM.1 trans (ZF.modelsKP native) P T P H).mp generic).2
  have O := product.order_l native
  have hE : E.Models ZF := preserves_zf_l O native g
  obtain_dep ⟨j,ground,forward,backward⟩ := rp_background_l hM source trans native hw fa product generic
  obtain_dep ⟨y,⟨ry,readY⟩,_⟩ := backward x real
  obtain_dep ⟨z,rz,binary,decode,n,C,S,τ,σ,hn,stage,nt,ns,vy,vz⟩ :=
    ry.binary_l native hw fa product g j ground
  obtain_dep ⟨_,b,⟨rb,readB⟩,_⟩ := forward z rz
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨j₀,checks,jf,ji⟩ := check_map_l O native g hp
  have same : j₀ = j := funext fun a => (gval_check_map_l O native g hp j₀ checks a (j a)).mp (ground a)
  subst j₀
  obtain_dep ⟨bits,decoded⟩ := readB.binary_decode_l native hM hE Subtype.val (fun _ _ eq => Subtype.ext eq)
    (smem_full_l I source trans) j ji jf (hw.isOrdinal (ZF.modelsKP native)) rb.1 real.1 readY binary decode
  exact_pack ⟨b,rb,bits,decoded,j,ground,y,z,ry,rz,readY,readB,binary,decode,n,C,S,τ,σ,hn,stage,nt,ns,vy,vz⟩

include trans in
theoremₛ Rp_name_d.background_image_l {ω A P T U σ : (N).Domain} {H : M.Domain}
    (hw) (fa : (N).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) A ω U) (product generic)
    (name : Rp_name_d native ω A P σ)
    {Z : (extension_l N native P T P (fun p => M.mem p.val H)).Domain}
    (value : Qval_d N P T P (fun p => M.mem p.val H) σ Z)
    (e : (extension_l N native P T P (fun p => M.mem p.val H)).Domain → M.Domain)
    (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, (extension_l N native P T P (fun p => M.mem p.val H)).mem b a ∧ e b = y)
    (fixed : ∀ a y, Gval_d N P T P (fun p => M.mem p.val H) a y → e y = a.val) :
    ∀ x, M.mem x (e Z) ↔ Rp_bg_d hM source native ω A T H x := by
  let G : (N).Domain → Prop := fun p => M.mem p.val H
  let E := extension_l N native P T P G
  have g := ((source.generic_code_l I hM.1 trans (ZF.modelsKP native) P T P H).mp generic).2
  have hE : E.Models ZF := preserves_zf_l (product.order_l native) native g
  obtain_dep ⟨Z',value',members⟩ := name.value_l native hw fa product g
  have eq : Z' = Z := qval_unique_l value' value
  subst Z'
  obtain_dep ⟨j,ground,forward,backward⟩ := rp_background_l hM source trans native hw fa product generic
  have readEq {y : E.Domain} {x : M.Domain} (fy : Fn0_d (j ω) (j ω) y)
      (fx : Rp_bg_d hM source native ω A T H x) (read : Fn_read_d Subtype.val j y x) : e y = x :=
    read.image_eq_l (ZF.modelsKP hM) (ZF.modelsKP hE) e ei ef (smem_full_l I source trans)
      (fun a => fixed a (j a) (ground a)) fy (fn0_function_l (ZF.modelsKP hM) fx.1).1.1
  intro x
  constructor
  · intro hx
    obtain_dep ⟨y,hy,ey⟩ := (ef Z x).mp hx
    obtain_dep ⟨fy,z,⟨fz,read⟩,_⟩ := forward y ((members y).mp hy)
    exact ((readEq fy fz read).symm.trans ey) ▸ fz
  · intro hx
    obtain_dep ⟨y,⟨fy,read⟩,_⟩ := backward x hx
    exact (ef Z x).mpr ⟨y,(members y).mpr fy,readEq (forward y fy).1 hx read⟩

end YesMetaZFC.Model.Forcing.Internal
