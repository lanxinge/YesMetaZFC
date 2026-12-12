import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramSet
import YesMetaZFC.Model.SetTheory.Internal.SigmaOnePrefix

/-! # 从有限尾赋值读取 Σ₁ 集合参数

低编号保留给固定矩阵。较高坐标给出有穷值集，默认值放在赋值列之外。
最后只绑定矩阵坐标，共同界及值集的枚举保持原位。 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sg_query_d / sg_query_m (D n m F V W j u k r q) in M using I :=
  ⟪∃ t a b c e, Formula.satisfies_isSuccessor_iff(t, n) ∧ Sg_bset_d(D, t, n, m, F, V, j, k, a) ∧
    Sb_at_d[1] (F, b, u, n) ∧ Sb_and_d(F, c, a, b) ∧ Sb_and_d(F, e, r, c) ∧ Sg_bind_d(k, m, F, W, e, q)⟫

/-- 对同一个有界矩阵和任意内部有限长度，构造真实的 Σ₁ 查询及编译证书。 -/
theorem sg_query_build_l (Z : M.Models ZF) {ω D n j u k N F T r : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) (kw : M.mem k ω) (kn : M.mem k n) (jk : M.mem j k) (uk : M.mem u k)
    (hF : Sfm_d I ω N F) (hT : Sb_roots_d I F N T) (rT : M.mem r T) :
    ∃ m G T' U q V W, Sbuild_d I ω N F m G q ∧ Ss1_roots_d I G m T' U ∧ M.mem q U ∧
      Sg_query_d I D n m G V W j u k r q := by
  let K := ZF.modelsKP Z
  let ow := hw.isOrdinal K
  obtain_dep ⟨t, nt, tw⟩ := hw.1.2 n nw
  have tn := nt.predecessor_mem
  have tk := (ow.mem tw).transitive n tn k kn
  have tj := (ow.mem tw).transitive k tk j jk
  have ne {i} (it : M.mem i t) : t ≠ i := fun eq => KP.mem_irrefl_d K t (eq.symm ▸ it)
  obtain_dep ⟨m₁,F₁,T₁,a,V,h₁,hT₁,T₁',aT,range⟩ := sg_bset_build_l I Z (D := D) hw tw nw
    (ow.transitive t tw j tj) kw (ne tj) (ne tk) hF hT
  obtain_dep ⟨m₂,F₂,T₂,h₂,hT₂,T₂',bT,eq⟩ := sb_atom_build_l I Z hw h₁.program hT₁ 1 (by decide)
    (ow.transitive k kw u uk) nw
  obtain_dep ⟨m₃,F₃,c,T₃,h₃,hT₃,T₃',cT,pair⟩ := sb_and_cert_l I Z hw h₂.program hT₂ (T₂' _ aT) bT
  obtain_dep ⟨m₄,F₄,e,T₄,h₄,hT₄,_,eT,body⟩ := sb_and_cert_l I Z hw h₃.program hT₃
    (T₃' _ (T₂' _ (T₁' _ rT))) cT
  obtain_dep ⟨m,G,U,q,W,h₅,hU,qU,bind⟩ := sg_bind_build_l I Z hw kw h₄.program
    ⟨hT₄,hT₄.1,fun _ h => .inl h⟩ eT
  let g₄ := h₄.comp I h₅
  let g₃ := h₃.comp I g₄
  let g₂ := h₂.comp I g₃
  exact ⟨m,G,T₄,U,q,V,W,h₁.comp I g₂,hU,qU,t,a,m₁,c,e,nt,range.extend_l I g₂,
    eq.extend_l I g₃,pair.extend_l I g₄,body.extend_l I h₅,bind⟩

/-- 译式从原赋值的有效尾坐标读取集合，从域外坐标读取默认参数。 -/
theorem Sg_query_d.read_l (Z : M.Models ZF) {ω D n m F V W j u k r q : M.Domain}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (kw : M.mem k ω) (kn : M.mem k n) (jk : M.mem j k) (uk : M.mem u k)
    (Dk : M.SuccessorOf D k) (hF : Sfm_d I ω m F) (h : Sg_query_d I D n m F V W j u k r q)
    {c X A R E f p b P} (hs : Spred_d I c X A R) (tr : M.TransitiveSet X)
    (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E) (np : M.PairMember I n p f) (kb : M.PairMember I k b f)
    (hp : M.MemberSubset P b)
    (spec : ∀ x, M.mem x P ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x f) :
    Ssat_d I X R E F m q f ↔ ∃ h, M.mem h E ∧ Senv_tail_d I ω k f h ∧
      M.PairMember I j P h ∧ M.PairMember I u p h ∧ Ssat_d I X R E F m r h := by
  let K := ZF.modelsKP Z
  let ow := hw.isOrdinal K
  obtain_dep ⟨t,a,e,s,z,nt,bset,idp,pair,body,bind⟩ := h
  obtain_dep ⟨t',nt',t'w⟩ := hw.1.2 n nw
  have eq := Structure.SuccessorOf.eq Z.1 nt' nt
  subst t'
  have tn := nt.predecessor_mem
  have tk := (ow.mem t'w).transitive n tn k kn
  have tj := (ow.mem t'w).transitive k tk j jk
  have ns := (ow.mem t'w).transitive n tn
  have ir := KP.mem_irrefl_d K k
  have nk : ¬ M.mem n k := fun h => ir ((ow.mem kw).transitive n h k kn)
  obtain_dep ⟨H,hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  have read h (he : M.mem h E) (tail : Senv_tail_d I ω k f h) :
      Ssat_d I X R E F m z h ↔ M.PairMember I j P h ∧ M.PairMember I u p h ∧ Ssat_d I X R E F m r h := by
    obtain_dep ⟨P',_,jP⟩ := ((hE h).mp he).2.2 j (ow.transitive k kw j jk)
    obtain_dep ⟨p',_,up⟩ := ((hE h).mp he).2.2 u (ow.transitive k kw u uk)
    have np' := (tail n nw nk p).mp np
    have kb' := (tail k kw ir b).mp kb
    have range x : M.mem x P ↔ ∃ i, M.mem i n ∧ ¬ M.mem i D ∧ M.PairMember I i x h := by
      refine (spec x).trans (exists_congr fun i => and_congr_right fun ni => and_congr_right fun iD => ?_)
      exact tail i (ow.transitive n nw i ni) (fun ik => iD ((Dk i).mpr (.inl ik))) x
    have ha : Ssat_d I X R E F m a h ↔ P' = P :=
      (bset.read_l I Z hw t'w nw tj tk ns hF hs tr hE he jP kb').trans ⟨fun h =>
        Z.1.eq_of_same_members P' P fun x => ⟨fun hx => (range x).mpr ((h.2 x (h.1 x hx)).mp hx),
          fun hx => (h.2 x (hp x hx)).mpr ((range x).mp hx)⟩, fun eq => eq.symm ▸ ⟨hp,fun x _ => range x⟩⟩
    have hb := sb_at_eq_l I Z hF hH idp hE he up np'
    have pairEq {i x y} (ix : M.PairMember I i x h) : x = y ↔ M.PairMember I i y h :=
      ⟨fun eq => eq ▸ ix, ((hE h).mp he).1.2 i x y ix⟩
    exact (sb_and_read_l I Z hF hH body he).trans ((and_congr_right fun _ => sb_and_read_l I Z hF hH pair he).trans
      ⟨fun ⟨hr,ha',hb'⟩ => ⟨(pairEq jP).mp (ha.mp ha'),(pairEq up).mp (hb.mp hb'),hr⟩,
        fun ⟨hP,hp,hr⟩ => ⟨hr,ha.mpr ((pairEq jP).mpr hP),hb.mpr ((pairEq up).mpr hp)⟩⟩)
  exact (bind.read_l I Z hw kw hF hE hf).trans (exists_congr fun h => and_congr_right fun he =>
    and_congr_right fun tail => read h he tail)

end YesMetaZFC.SetTheory.Internal
