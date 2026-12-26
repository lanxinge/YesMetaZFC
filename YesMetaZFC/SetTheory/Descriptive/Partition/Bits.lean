import YesMetaZFC.SetTheory.Descriptive.Partition.TwoBlocks
open scoped YesMetaZFC.Tactic.Slim

/-! # 同时稳定 κ 个二值问题

若有最早一位在每个尾段都变化，合并此前各位的稳定界。
在该界以后取两个前后分离的块，可以使这一位按任一方向变化。
这与两块间的字典序比较齐次矛盾。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Kb_high_d / kb_high_m (τ A d f) in M :=
  ⟪Kp_inc_d(τ,A,f) ∧ ∀ i x, Rd_entry_d(i,x,f) → d ∈ x⟫

set_predicate Kb_still_d / kb_still_m (τ A P i d) in M :=
  ⟪∀ f g, Kb_high_d(τ,A,d,f) → Kb_high_d(τ,A,d,g) → (Rd_entry_d(i,f,P) ↔ Rd_entry_d(i,g,P))⟫

set_predicate Kb_limit_d / kb_limit_m (τ A P δ i) in M :=
  ⟪∃ d ∈ δ, Kb_still_d(τ,A,P,i,d)⟫

variable {κ δ τ A P i d : M.Domain}
    (cap : Kp_bound_d I κ δ) (sub : M.MemberSubset A δ)
include cap sub

theoremₛ kb_cut_l {X} (size : M.CardinalLessOrEqual I X κ)
    (stable : ∀ i, M.mem i X → Kb_limit_d τ A P δ i) :
    ∃ d, M.mem d δ ∧ ∀ i, M.mem i X → Kb_still_d τ A P i d := by
  obtainₛ (point) f,fn,read := ⟪i ∈ X ↦ b ∈ δ | b ∈ δ ∧ Kb_still_d(τ,A,P,i,b) ∧
    (∀ c ∈ b, ¬ Kb_still_d(τ,A,P,i,c))⟫ using I
  case total =>
    intro i hi
    obtain ⟨a,ha,ok⟩ := stable i hi
    letₛ E := ⟪c ∈ δ | Kb_still_d(τ,A,P,i,c)⟫
    obtain ⟨b,hb,min⟩ := KP.mem_minimal_exists_d k ⟨a,(hE a).mpr ⟨ha,ok⟩⟩
    obtain ⟨bd,h⟩ := (hE b).mp hb
    exact ⟨b,bd,h,fun c cb hc => min c ((hE c).mpr ⟨cap.ord.transitive _ bd _ cb,hc⟩) cb⟩
  case unique =>
    rintro i _ b c ⟨bd,hb,min⟩ ⟨cd,hc,least⟩
    rcases cap.ord.compare_eq_l Z.1 bd cd with eq | bc | cb
    · exact eq
    · exact (least b bc hb).elim
    · exact (min c cb hc).elim
  obtain ⟨d,hd,upper⟩ := (cap.restrict_l Z size).bound f fn
  refine ⟨d,hd,fun i hi => ?_⟩
  obtain ⟨b,_,ib⟩ := fn.2.2 i hi
  have lower {u} (h : Kb_high_d τ A d u) : Kb_high_d τ A b u :=
    ⟨h.1,fun j x jx => (cap.ord.mem (sub _ (h.1.1.bound_l jx).2)).transitive _ (h.2 j x jx) _ (upper i b ib)⟩
  exact fun u v hu hv => ((read i b).mp ib).2.2.1 u v (lower hu) (lower hv)

omit cap sub in
theoremₛ kb_vary_l (bad : ¬ Kb_limit_d τ A P δ i) (hd : M.mem d δ) :
    ∃ f g, Kb_high_d τ A d f ∧ Kb_high_d τ A d g ∧ Rd_entry_d i f P ∧ ¬ Rd_entry_d i g P := by
  apply Classical.byContradiction
  intro no
  exact bad ⟨d,hd,fun f g hf hg =>
    ⟨fun h => Classical.byContradiction fun n => no ⟨f,g,hf,hg,h,n⟩,
     fun h => Classical.byContradiction fun n => no ⟨g,f,hg,hf,h,n⟩⟩⟩

theoremₛ kb_after_l (size : M.CardinalLessOrEqual I τ κ) (hd : M.mem d δ)
    (bad : ¬ Kb_limit_d τ A P δ i) {f} (hf : Kb_high_d τ A d f) :
    ∃ g u, Kb_high_d τ A d g ∧ Kb_high_d τ A d u ∧ Kb_before_d f g ∧ Kb_before_d f u ∧
      Rd_entry_d i g P ∧ ¬ Rd_entry_d i u P := by
  obtain ⟨j,hj,lt⟩ := (cap.restrict_l Z size).bound f (fn0_function_l k (hf.1.1.mono_target_l sub))
  have both : ∃ b, M.mem b δ ∧ (d = b ∨ M.mem d b) ∧ (j = b ∨ M.mem j b) := by
    rcases cap.ord.compare_eq_l Z.1 hd hj with eq | dj | jd
    · exact ⟨j,hj,Or.inl eq,Or.inl rfl⟩
    · exact ⟨j,hj,Or.inr dj,Or.inl rfl⟩
    · exact ⟨d,hd,Or.inl rfl,Or.inr jd⟩
  obtain ⟨b,hb,db,jb⟩ := both
  obtain ⟨g,u,hg,hu,ig,iu⟩ := kb_vary_l bad hb
  have low {v} (h : Kb_high_d τ A b v) : Kb_high_d τ A d v ∧ Kb_before_d f v := by
    have down t y (ty : Rd_entry_d t y v) {a} (ab : a = b ∨ M.mem a b) : M.mem a y :=
      ab.elim (fun eq => eq.symm ▸ h.2 _ _ ty)
        ((cap.ord.mem (sub _ (h.1.1.bound_l ty).2)).transitive _ (h.2 _ _ ty) _)
    exact ⟨⟨h.1,fun t y ty => down t y ty db⟩,fun s t x y sx ty =>
      (cap.ord.mem (sub _ (h.1.1.bound_l ty).2)).transitive _ (down t y ty jb) _ (lt s x sx)⟩
  exact ⟨g,u,(low hg).1,(low hu).1,(low hg).2,(low hu).2,ig,iu⟩

theoremₛ kb_all_l (ok : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I τ κ)
    (color : ∀ f g, Kp_inc_d τ A f → Kp_inc_d τ A g → Kb_before_d f g →
      ∀ u v, Kp_inc_d τ A u → Kp_inc_d τ A v → Kb_before_d u v →
        (Kb_less_d κ P f g ↔ Kb_less_d κ P u v)) :
    ∃ d, M.mem d δ ∧ ∀ i, M.mem i κ → Kb_still_d τ A P i d := by
  apply kb_cut_l Z cap sub (ZF.exists_inclusionInjection Z I (fun _ h => h))
  intro a ha
  apply Classical.byContradiction
  intro no
  letₛ E := ⟪i ∈ κ | ¬ Kb_limit_d(τ,A,P,δ,i)⟫
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ⟨a,(hE a).mpr ⟨ha,no⟩⟩
  obtain ⟨ik,bad⟩ := (hE i).mp hi
  have prev j (ji : M.mem j i) : Kb_limit_d τ A P δ j := Classical.byContradiction fun h =>
    min j ((hE j).mpr ⟨ok.transitive _ ik _ ji,h⟩) ji
  obtain ⟨d,hd,early⟩ := kb_cut_l Z cap sub (ZF.exists_inclusionInjection Z I (ok.transitive _ ik)) prev
  obtain ⟨f,u,hf,hu,if',iu⟩ := kb_vary_l bad hd
  obtain ⟨_,g,_,hg,_,fg,_,ig⟩ := kb_after_l Z cap sub size hd bad hf
  obtain ⟨v,_,hv,_,uv,_,iv,_⟩ := kb_after_l Z cap sub size hd bad hu
  have yes : Kb_less_d κ P f g := ⟨i,ik,if',ig,fun j ji => early j ji f g hf hg⟩
  obtain ⟨j,jk,ju,jv,same⟩ := (color f g hf.1 hg.1 fg u v hu.1 hv.1 uv).mp yes
  rcases ok.compare_eq_l Z.1 ik jk with rfl | ij | ji
  · exact iu ju
  · exact iu ((same i ij).mpr iv)
  · exact jv ((early j ji u v hu hv).mp ju)

noncomputable defₛ Kb_uniform_d (τ δ κ : M.Domain) : Prop :=
  ∀ P, ∃ A, M.MemberSubset A δ ∧ Oc_unbounded_d δ A ∧
    ∀ f g, Kp_inc_d τ A f → Kp_inc_d τ A g → ∀ i, M.mem i κ → (Rd_entry_d i f P ↔ Rd_entry_d i g P)

omit sub in
theoremₛ Kb_compare_d.uniform_l (ok : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I τ κ)
    (cmp : Kb_compare_d τ δ κ) : Kb_uniform_d τ δ κ := by
  intro P
  obtain ⟨A,sub,un,color⟩ := cmp P
  obtain ⟨d,hd,still⟩ := kb_all_l Z cap sub ok size color
  letₛ Q := ⟪x ∈ A | d ∈ x⟫
  have high {f} (h : Kp_inc_d τ Q f) : Kb_high_d τ A d f :=
    ⟨⟨h.1.mono_target_l (fun x hx => ((hQ x).mp hx).1),h.2⟩,
      fun _ x sx => ((hQ x).mp (h.1.bound_l sx).2).2⟩
  refine ⟨Q,fun x hx => sub _ ((hQ x).mp hx).1,?_,fun f g hf hg i hi => still i hi f g (high hf) (high hg)⟩
  intro j hj
  rcases cap.ord.compare_eq_l Z.1 hd hj with rfl | dj | jd
  · obtain ⟨x,hx,dx⟩ := un _ hd
    exact ⟨x,(hQ x).mpr ⟨hx,dx⟩,dx⟩
  · obtain ⟨x,hx,jx⟩ := un _ hj
    exact ⟨x,(hQ x).mpr ⟨hx,(cap.ord.mem (sub _ hx)).transitive _ jx _ dj⟩,jx⟩
  · obtain ⟨x,hx,dx⟩ := un _ hd
    exact ⟨x,(hQ x).mpr ⟨hx,dx⟩,(cap.ord.mem (sub _ hx)).transitive _ dx _ jd⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- AD 给出的共同标号空间。δ 先于表选择，齐次集依赖表。 -/
theoremₛ kp_uniform_l {ω B κ τ} (cap : Ao_bound_d I ω B κ) (ad : AD_d I) (ot : M.IsOrdinal τ)
    (small : M.CardinalLessOrEqual I τ κ) (large : M.CardinalLessOrEqual I κ τ) :
    ∃ δ, Kp_bound_d I κ δ ∧ Kb_uniform_d τ δ κ := by
  obtain ⟨d,z,o,dw,two⟩ := kb_two_l Z cap.base.1
  obtain ⟨ρ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I τ two.ord
  have or' := ZF.ordinalMultiplication_isOrdinal Z I ot two.ord mul
  have dw' : M.CardinalLessOrEqual I d ω :=
    ZF.exists_inclusionInjection Z I ((cap.base.1.isOrdinal (ZF.modelsKP Z)).transitive _ dw)
  have rk := cap.multiply_l Z ot two.ord small (dw'.comp_l Z cap.card.2) mul
  have tr : M.CardinalLessOrEqual I τ ρ := by
    obtainₛ (point) f,fn,read := ⟪s ∈ τ ↦ j ∈ ρ | Kv_cell_d(τ,d,z,s,j)⟫ using I
    case value =>
      intro s hs
      obtain ⟨j,c⟩ := kv_cell_l Z ot two.ord two.zero hs
      refine ⟨j,c.mem_l Z ot two.ord mul,c,fun i e => ?_⟩
      have oi := e.mem_l Z ot two.ord mul
      have oj := c.mem_l Z ot two.ord mul
      have no := fun (h : M.mem z z ∨ z = z ∧ M.mem s s) =>
        h.elim (KP.mem_irrefl_d (ZF.modelsKP Z) z) fun l => KP.mem_irrefl_d (ZF.modelsKP Z) s l.2
      exact (or'.compare_eq_l Z.1 oj oi).resolve_right fun h =>
        h.elim (fun ji => no ((c.compare_l Z ot two.ord e).mp ji))
          (fun ij => no ((e.compare_l Z ot two.ord c).mp ij))
    exact ⟨f,fn,fun i j t a b => (((read i t).mp a).2.same_l Z ot two.ord ((read j t).mp b).2).2⟩
  obtain ⟨δ,bound,hom⟩ := kp_exponent_l Z cap ad or' rk (large.comp_l Z tr)
  exact ⟨δ,bound,(kb_compare_l Z ot two mul hom).uniform_l Z bound cap.card.1.1 small⟩

end YesMetaZFC.SetTheory.Descriptive
