import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram
import YesMetaZFC.Model.SetTheory.Internal.UniversalClosure
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! # 内部有限存在前缀的语法证书

每追加一个存在量词，根表就记下新行和原根。核验只读实际程序。真值等价于
在原赋值上保留前缀外的坐标，并选择一张使原式为真的完整赋值。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sg_bind_d / sg_bind_m (n m F V p q) in M using I :=
  ⟪∃ l, Formula.satisfies_isSuccessor_iff(l, n) ∧ Formula.satisfies_isFunctionFromTo_iff(V, l, m) ∧
    st_entry(n, q, V) ∧ (∃ z, Formula.satisfies_isEmpty_iff(z) ∧ st_entry(z, p, V)) ∧
    (∀ i ∈ n, ∃ j ∈ l, Formula.satisfies_isSuccessor_iff(j, i) ∧
      ∃ a b, st_entry(i, a, V) ∧ st_entry(j, b, V) ∧ Sb_at_d[3] (F, b, i, a))⟫

private set_predicate Sg_bind_build_d / sg_bind_build_m (ω N F p T n) in M using I :=
  ⟪∃ m G U q V, Sfm_d(ω, m, G) ∧ Ss1_roots_d(G, m, T, U) ∧ Formula.satisfies_isRestriction_iff(F, G, N) ∧
    N ⊆ m ∧ q ∈ U ∧ Sg_bind_d(n, m, G, V, p, q)⟫

/-- 逐坐标绑定，返回实际 Σ₁ 程序和存在前缀的根表。 -/
theorem sg_bind_build_l (Z : M.Models ZF) {ω N F T U p n : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (hF : Sfm_d I ω N F) (hU : Ss1_roots_d I F N T U) (pU : M.mem p U) :
    ∃ m G W q V, Sbuild_d I ω N F m G q ∧ Ss1_roots_d I G m T W ∧ M.mem q W ∧ Sg_bind_d I n m G V p q := by
  let k := ZF.modelsKP Z
  let η : Env M 5 := ⟨fun i => [T,p,F,N,ω].get i, fun _ => F⟩
  let φ : UnarySchema 5 :=
    {code := closedₛ (sg_bind_build_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ Sg_bind_build_d I ω N F p T i := readₛ sg_bind_build_sat_l I Z.1 ..
  have ow := hw.isOrdinal k
  have all : ∀ i, M.mem i ω → Sg_bind_build_d I ω N F p T i := by
    intro i iw
    apply (sat i).mp
    apply hw.induction (fun j => φ.denote η j) (ZF.separation_exists_d Z φ η ω) ?_ ?_ i iw
    · intro z ze
      obtain_dep ⟨l, zl, _⟩ := hw.1.2 z (num_mem_l Z.1 hw (show Num_d 0 z from ze))
      obtain_dep ⟨V, fv, read⟩ := ZF.exists_constantFunction Z I (source := l) (hU.2.1 p pU)
      have zp := (read z p).mpr ⟨zl.predecessor_mem,rfl⟩
      have self : M.IsRestrictionOf I F F N := ⟨hF.2.1.2.1.1, fun i y => ⟨fun iy =>
        ⟨(hF.2.1.2.2 i).mpr ⟨y,iy⟩,iy⟩, And.right⟩⟩
      exact (sat z).mpr ⟨N,F,U,p,V,hF,hU,self,fun _ h => h,pU,l,zl,fv,zp,⟨z,ze,zp⟩,fun i hi => (ze i hi).elim⟩
    · intro i iw ih j ij
      obtain_dep ⟨m,G,W,q,V,hG,hW,cut,span,qW,l,il,fv,iq,init,rows⟩ := (sat i).mp ih
      obtain_dep ⟨a,G',W',g,hW',mW,op⟩ := ss1_ex_build_l I Z hw hG hW iw qW
      have old : Sbuild_d I ω N F m G q := ⟨hG,cut,span,hW.2.1 q qW⟩
      have eq := Structure.SuccessorOf.eq Z.1 il ij
      subst l
      obtain_dep ⟨t,it,tw⟩ := hw.1.2 i iw
      have eq := Structure.SuccessorOf.eq Z.1 it ij
      subst t
      obtain_dep ⟨l,jl,_⟩ := hw.1.2 j tw
      obtain_dep ⟨V',fv',read⟩ := Combinatorics.tr_append_l I k (ow.mem tw) jl (fv.mono_target_l I g.span) g.root
      have old_row {i x} (ix : M.PairMember I i x V) := (read i x).mpr (.inl ix)
      obtain_dep ⟨e,ez,ep⟩ := init
      refine (sat j).mpr ⟨a,G',W',m,V',g.program,hW',(old.comp I g).cut,(old.comp I g).span,mW,
        l,jl,fv',(read j m).mpr (.inr ⟨rfl,rfl⟩),⟨e,ez,old_row ep⟩,?_⟩
      intro r rj
      rcases (ij r).mp rj with ri | eq
      · obtain_dep ⟨s,sj,rs,x,y,rx,sy,test⟩ := rows r ri
        exact ⟨s,(jl s).mpr (.inl sj),rs,x,y,old_row rx,old_row sy,test.extend_l I g⟩
      · have e := Z.1.eq_of_same_members r i eq
        subst r
        exact ⟨j,jl.predecessor_mem,ij,q,m,old_row iq,(read j m).mpr (.inr ⟨rfl,rfl⟩),op⟩
  obtain_dep ⟨m,G,W,q,V,hG,hW,cut,span,qW,h⟩ := all n nw
  exact ⟨m,G,W,q,V,⟨hG,cut,span,hW.2.1 q qW⟩,hW,qW,h⟩

private set_predicate Sg_bind_eval_d / sg_bind_eval_m (ω X R E m F V l p i) in M using I :=
  ⟪i ∈ l → ∀ r, st_entry(i, r, V) → ∀ f ∈ E,
    (Ssat_d(X, R, E, F, m, r, f) ↔ ∃ g ∈ E, Senv_tail_d(ω, i, f, g) ∧ Ssat_d(X, R, E, F, m, p, g))⟫

theorem Sg_bind_d.read_l (Z : M.Models ZF) {ω n m F V p q : M.Domain} (hw : M.IsOmega ω)
    (nw : M.mem n ω) (hF : Sfm_d I ω m F) (h : Sg_bind_d I n m F V p q)
    {X R E f} (hE : M.IsFunctionSpace I E ω X) (hf : M.mem f E) :
    Ssat_d I X R E F m q f ↔ ∃ g, M.mem g E ∧ Senv_tail_d I ω n f g ∧ Ssat_d I X R E F m p g := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨l,nl,fv,nq,⟨z,ze,zp⟩,rows⟩ := h
  obtain_dep ⟨H,hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  let η : Env M 9 := ⟨fun i => [p,l,V,F,m,E,R,X,ω].get i, fun _ => F⟩
  let φ : UnarySchema 9 := {code := closedₛ (sg_bind_eval_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat i : φ.denote η i ↔ Sg_bind_eval_d I ω X R E m F V l p i := readₛ sg_bind_eval_sat_l I Z.1 ..
  have all : ∀ i, M.mem i ω → Sg_bind_eval_d I ω X R E m F V l p i := by
    intro i iw
    apply (sat i).mp
    apply hw.induction (fun j => φ.denote η j) (ZF.separation_exists_d Z φ η ω) ?_ ?_ i iw
    · intro e ee
      apply (sat e).mpr
      intro _ r er f fe
      have eq := Z.1.eq_of_same_members e z (fun x => iff_of_false (ee x) (ze x))
      subst e
      have eq := fv.1.2 z r p er zp
      subst r
      refine ⟨fun h => ⟨f,fe,fun _ _ _ _ => Iff.rfl,h⟩,?_⟩
      rintro ⟨g,ge,t,h⟩
      have eq := ((hE f).mp fe).1.1.eq_of_pairMember_iff Z.1 ((hE g).mp ge).1.1 fun i x => ⟨fun h =>
        (t i (((hE f).mp fe).input_mem_of_pairMember h) (ze i) x).mp h,
        fun h => (t i (((hE g).mp ge).input_mem_of_pairMember h) (ze i) x).mpr h⟩
      exact eq.symm ▸ h
    · intro i iw ih j ij
      apply (sat j).mpr
      intro jl r jr f fe
      have in' : M.mem i n := ((nl j).mp jl).elim
        (fun jn => (ow.mem nw).transitive j jn i ij.predecessor_mem)
        (fun eq => Z.1.eq_of_same_members j n eq ▸ ij.predecessor_mem)
      obtain_dep ⟨s,_,is,a,b,ia,sb,op⟩ := rows i in'
      have eq := Structure.SuccessorOf.eq Z.1 is ij
      subst s
      have eq := fv.1.2 j b r sb jr
      subst b
      obtain_dep ⟨c,rc,ex⟩ := op
      rw [ssat_exists_l I Z hF hH rc ex fe]
      have old := (sat i).mp ih ((nl i).mpr (.inl in')) a ia
      constructor
      · rintro ⟨x,u,xX,upd,hu⟩
        have ue := (hE u).mpr (upd.function_l I ((hE f).mp fe) iw xX)
        obtain_dep ⟨g,ge,tail,hg⟩ := (old u ue).mp hu
        refine ⟨g,ge,fun k kw kj y => ?_,hg⟩
        have ne : k ≠ i := fun eq => kj (eq.symm ▸ ij.predecessor_mem)
        have ki : ¬ M.mem k i := fun ki => kj ((ij k).mpr (.inl ki))
        exact ((upd.2 k y).trans ⟨fun h => h.elim (fun h => (ne h.1).elim) And.right,
          fun h => .inr ⟨ne,h⟩⟩).symm.trans (tail k kw ki y)
      · rintro ⟨g,ge,tail,hg⟩
        obtain_dep ⟨x,xX,ix⟩ := ((hE g).mp ge).2.2 i iw
        obtain_dep ⟨u,upd,fu⟩ := senv_update_exists_l I Z ((hE f).mp fe) iw xX
        refine ⟨x,u,xX,upd,(old u ((hE u).mpr fu)).mpr ⟨g,ge,fun k kw ki y => ?_,hg⟩⟩
        by_cases eq : k = i
        · subst k
          exact (upd.2 i y).trans ⟨fun h => h.elim (fun e => e.2.symm ▸ ix) (fun h => (h.1 rfl).elim),
            fun iy => .inl ⟨rfl,((hE g).mp ge).1.2 i y x iy ix⟩⟩
        · have kj : ¬ M.mem k j := fun kj => ((ij k).mp kj).elim ki (fun e => eq (Z.1.eq_of_same_members k i e))
          exact ((upd.2 k y).trans ⟨fun h => h.elim (fun h => (eq h.1).elim) And.right,
            fun h => .inr ⟨eq,h⟩⟩).trans (tail k kw kj y)
  balance [all, nl.predecessor_mem]

end YesMetaZFC.SetTheory.Internal
