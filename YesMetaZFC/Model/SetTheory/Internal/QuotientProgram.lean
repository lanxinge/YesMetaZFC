import YesMetaZFC.Model.SetTheory.Internal.FunctionCode
import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation
import YesMetaZFC.Model.SetTheory.Internal.Support

/-! # 内部程序的名字赋值

b 以下是原程序槽位，左右的赋值按名字图 J 对应。
从 b 到 s 的半开区间保存解释所用的固定参数。
两种约束在存在量词改写原槽位时同时保持。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω X R E Y S D J b s h n F r f g m G t H c e i j x y p q a : M.Domain}

set_predicate Sbuild_formula_d / sbuild_m (ω n F m G u) in M using I satisfies sbuild_read_l :=
  ⟪sfm_sat_l(ω, m, G) ∧ Formula.satisfies_isRestriction_iff(F, G, n) ∧ n ⊆ m ∧ u ∈ m⟫

@[simp] theoremₛ sbuild_closed_l {d} (ω n F m G u : Term d)
    (hw : ω.freeSupport = []) (hn : n.freeSupport = []) (hF : F.freeSupport = [])
    (hm : m.freeSupport = []) (hG : G.freeSupport = []) (hu : u.freeSupport = []) :
    (sbuild_m (𝒞 := 𝒞) ω n F m G u).FreeClosed := by
  simp -implicitDefEqProofs [sbuild_m,Definitional.Formula.FreeClosed,hw,hn,hF,hm,hG,hu]

theoremₛ sbuild_sat_l (hE : Extensional M) .. (ρ : Env M d) (ω n F m G u) :
    Formula.satisfies ρ (sbuild_m (𝒞 := 𝒞) ω n F m G u) ↔
      Sbuild_d I (ω.eval ρ) (n.eval ρ) (F.eval ρ) (m.eval ρ) (G.eval ρ) (u.eval ρ) := by
  simp only [sbuild_m,Formula.satisfies_conj_iff,sfm_sat_l I hE,
    Formula.satisfies_isRestriction_iff I,Formula.satisfies_subset_iff,Formula.satisfies_mem_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.program,h.cut,h.span,h.root⟩⟩

set_predicate Sq_match_d / sq_match_m (b J f g) in M using I :=
  ⟪∀ i ∈ b, ∀ x p, st_entry(i,x,f) → st_entry(i,p,g) → st_entry(p,x,J)⟫

set_predicate Sq_keep_d / sq_keep_m (b s h g) in M using I :=
  ⟪∀ i ∈ s, i ∉ b → ∀ p, st_entry(i,p,h) → st_entry(i,p,g)⟫

set_predicate Sq_compile_d / sq_compile_m (ω X R E Y S D J b s h n F r) in M using I :=
  ⟪∀ m G, Sfm_d(ω,m,G) → ∃ l H t, sbuild_sat_l(ω,m,G,l,H,t) ∧
    ∀ f ∈ E, ∀ g ∈ D, Sq_match_d(b,J,f,g) → Sq_keep_d(b,s,h,g) →
      (Ssat_d(Y,S,D,H,l,t,g) ↔ Ssat_d(X,R,E,F,n,r,f))⟫

theoremₛ Sq_match_d.update_l (rel : Sq_match_d I b J f g) {u v}
    (name : M.PairMember I p x J) (uf : Senv_update_d I f i x u) (ug : Senv_update_d I g i p v) :
    Sq_match_d I b J u v := by
  intro j jb y q jy jq
  rcases (uf.2 j y).mp jy with ⟨rfl,rfl⟩ | ⟨ne,jf⟩
  · rcases (ug.2 j q).mp jq with ⟨_,rfl⟩ | ⟨ne,_⟩
    · exact name
    · exact (ne rfl).elim
  · rcases (ug.2 j q).mp jq with ⟨eq,_⟩ | ⟨_,jg⟩
    · exact (ne eq).elim
    · exact rel j jb y q jf jg

theoremₛ Sq_keep_d.update_l (keep : Sq_keep_d I b s h g) {v}
    (ib : M.mem i b) (ug : Senv_update_d I g i p v) : Sq_keep_d I b s h v := by
  intro j js jb y jy
  exact (ug.2 j y).mpr (.inr ⟨fun eq => jb (eq.symm ▸ ib),keep j js jb y jy⟩)

end YesMetaZFC.SetTheory.Internal
