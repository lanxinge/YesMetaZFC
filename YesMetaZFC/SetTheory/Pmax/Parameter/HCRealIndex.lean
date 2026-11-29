import YesMetaZFC.SetTheory.Descriptive.Coding.RelationCode
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

/-! # 纯实参数的自然数索引与二元关系码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 两个实数逐项给出同一个自然数配对双射的逆坐标。 -/
structure Kc_index_d (I : kpair_convention_l.Interpretation M) (ω f g : M.Domain) : Prop where
  fst : Fn0_d ω ω f
  snd : Fn0_d ω ω g
  read : ∀ k i j, (Rd_entry_d k i f ∧ Rd_entry_d k j g) ↔
    M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 自然数方块的完整规范次序坍塌，值域仍是同一 ω。 -/
theorem kc_natural_square_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ P J, M.IsCartesianProduct I P ω ω ∧ Oc_square_d ω P ω J := by
  have ow := hw.isOrdinal kp
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain ⟨η,h,sq⟩ := oc_square_exists_l Z ow prod
  have sub : M.MemberSubset η ω := by
    intro k hk
    obtain ⟨p,hp,pk⟩ := sq.2.2.2.2.1 k hk
    obtain ⟨i,iw,j,jw,pair⟩ := (prod p).mp hp
    exact oc_pair_natural_l I Z hw iw jw ((sq.codes_l Z i j k).mpr ⟨p,hp,pair,pk⟩).1
  have ηeq : η = ω := Z.1.eq_of_same_members _ _ fun k => ⟨sub k,fun kw => by
    obtain ⟨i,step,iw⟩ := hw.1.2 k kw
    obtain ⟨p,pair⟩ := (I).total i i
    have pP := (prod p).mpr ⟨i,iw,i,iw,pair⟩
    obtain ⟨d,dη,pd⟩ := sq.2.2.2.1.2.1 p pP
    exact sq.2.2.1.transitive d dη k (oc_pair_left_bound_l I Z hw iw iw
      ((sq.codes_l Z i i d).mpr ⟨p,pP,pair,pd⟩).1 k step.predecessor_mem)⟩
  exact ⟨P,h,prod,ηeq ▸ sq⟩

theorem kc_index_exists_l {ω : M.Domain} (hw : M.IsOmega ω) : ∃ f g, Kc_index_d I ω f g := by
  obtain ⟨P,h,prod,sq⟩ := kc_natural_square_l Z hw
  have bij : M.IsSetBijectionFromTo I h P ω := by
    refine ⟨⟨fn0_function_l kp sq.2.2.2.1,?_⟩,sq.2.2.2.2.1⟩
    intro p q k pk qk
    have pP := (sq.2.2.2.1.bound_l pk).1
    have qP := (sq.2.2.2.1.bound_l qk).1
    obtain ⟨i,_,j,_,pij⟩ := (prod p).mp pP
    obtain ⟨a,_,b,_,qab⟩ := (prod q).mp qP
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ((sq.codes_l Z i j k).mpr ⟨p,pP,pij,pk⟩).1
      ((sq.codes_l Z a b k).mpr ⟨q,qP,qab,qk⟩).1
    exact kpair_unique_l M Z.1 pij qab
  obtain ⟨e,eb,read⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain ⟨a,left⟩ := tp_left_l I Z prod
  obtain ⟨f,ff,fc⟩ := ZF.fseq_compose_l I Z left.1 eb.1.1
  obtain ⟨g,gg,gc⟩ := tp_right_l I Z prod eb.1.1
  refine ⟨f,g,fn0_of_function_l kp ff,fn0_of_function_l kp gg,fun k i j => ⟨?_,?_⟩⟩
  · rintro ⟨ki,kj⟩
    obtain ⟨p,kp₀,pi⟩ := (fc.2 k i).mp ki
    obtain ⟨pP,v,piv⟩ := (left.2 p i).mp pi
    obtain ⟨q,u,kq,quj⟩ := (gc k j).mp kj
    have eq := eb.1.1.1.2 k q p kq kp₀
    change q = p at eq
    subst q
    have pair : KPair_d M p i j := (kpair_injective_l M piv quj).2 ▸ piv
    exact ⟨ff.output_mem_of_pairMember ki,gg.output_mem_of_pairMember kj,
      ((sq.codes_l Z i j k).mpr ⟨p,pP,pair,(read k p).mp kp₀⟩).1⟩
  · rintro ⟨iw,jw,code⟩
    obtain ⟨p,pP,pair,pk⟩ := (sq.codes_l Z i j k).mp ⟨code,oc_pair_natural_l I Z hw iw jw code⟩
    have ke := (read k p).mpr pk
    exact ⟨(fc.2 k i).mpr ⟨p,ke,(left.2 p i).mpr ⟨pP,j,pair⟩⟩,(gc k j).mpr ⟨p,i,ke,pair⟩⟩

/-- 实数图的全部 Kuratowski 坐标恰好枚举内部自然数。 -/
theorem kc_digits_l {ω f i : M.Domain} (ff : Fn0_d ω ω f) :
    M.mem i ω ↔ ∃ p, M.mem p f ∧ ∃ t, M.mem t p ∧ M.mem i t := by
  constructor
  · intro iw
    obtain ⟨y,_,p,code,pf⟩ := ff.2.1 i iw
    obtain ⟨t,tp,it⟩ := (kpair_union_l M code i).mpr (.inl rfl)
    exact ⟨p,pf,t,tp,it⟩
  · rintro ⟨p,pf,t,tp,it⟩
    obtain ⟨a,aw,b,bw,ab⟩ := ff.1 p pf
    exact ((kpair_union_l M ab i).mp ⟨t,tp,it⟩).elim (fun e => e.symm ▸ aw) (fun e => e.symm ▸ bw)

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 通过实际实数图给自然数量词提供纯有界的语法。 -/
def kc_all_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
  Formula.forallMem f (Formula.forallMem .newest (Formula.forallMem .newest
    (φ.bind (Fin.cases .newest (fun i => .bound i.succ.succ.succ)))))

def kc_some_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
  Formula.existsMem f (Formula.existsMem .newest (Formula.existsMem .newest
    (φ.bind (Fin.cases .newest (fun i => .bound i.succ.succ.succ)))))

theorem kc_all_delta_l {n} {f : Term n} {φ : Formula 1 (n+1)} (h : φ.IsDelta0) : (kc_all_m f φ).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (h.bind_l _)))

theorem kc_some_delta_l {n} {f : Term n} {φ : Formula 1 (n+1)} (h : φ.IsDelta0) : (kc_some_m f φ).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (h.bind_l _)))

private theorem kc_bind_sat_l {n} (ρ : Env M n) (φ : Formula 1 (n+1)) (p t i : M.Domain) :
    Formula.satisfies (((ρ.push p).push t).push i) (φ.bind (Fin.cases .newest (fun i => .bound i.succ.succ.succ))) ↔
      Formula.satisfies (ρ.push i) φ := by
  let τ : Fin (n+1) → Term (n+3) := Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  change Formula.satisfies (((ρ.push p).push t).push i) (φ.bind τ) ↔ Formula.satisfies (ρ.push i) φ
  rw [Formula.satisfies_bind]
  have eq : (⟨fun k => (τ k).eval (((ρ.push p).push t).push i),
      ρ.free⟩ : Env M (n+1)) = ρ.push i := by
    congr 1
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  exact Iff.of_eq (congrArg (fun v => Formula.satisfies v φ) eq)

theorem kc_all_sat_l {n} (ρ : Env M n) (f : Term n) (φ : Formula 1 (n+1)) {ω : M.Domain}
    (ff : Fn0_d ω ω (f.eval ρ)) : Formula.satisfies ρ (kc_all_m f φ) ↔
      ∀ i, M.mem i ω → Formula.satisfies (ρ.push i) φ := by
  simp only [kc_all_m,Formula.satisfies_forallMem_iff,kc_bind_sat_l,Definitional.Term.eval_newest]
  exact ⟨fun h i iw => ((kc_digits_l ff).mp iw).elim fun p ⟨pf,t,tp,it⟩ => h p pf t tp i it,
    fun h p pf t tp i it => h i ((kc_digits_l ff).mpr ⟨p,pf,t,tp,it⟩)⟩

theorem kc_some_sat_l {n} (ρ : Env M n) (f : Term n) (φ : Formula 1 (n+1)) {ω : M.Domain}
    (ff : Fn0_d ω ω (f.eval ρ)) : Formula.satisfies ρ (kc_some_m f φ) ↔
      ∃ i, M.mem i ω ∧ Formula.satisfies (ρ.push i) φ := by
  simp only [kc_some_m,Formula.satisfies_existsMem_iff,kc_bind_sat_l,Definitional.Term.eval_newest]
  exact ⟨fun ⟨p,pf,t,tp,i,it,h⟩ => ⟨i,(kc_digits_l ff).mpr ⟨p,pf,t,tp,it⟩,h⟩,
    fun ⟨i,iw,h⟩ => ((kc_digits_l ff).mp iw).elim fun p ⟨pf,t,tp,it⟩ => ⟨p,pf,t,tp,i,it,h⟩⟩

theorem kc_all_closed_l {n} (f : Term n) (φ : Formula 1 (n+1)) (hf : f.freeSupport = [])
    (hφ : φ.FreeClosed) : (kc_all_m f φ).FreeClosed := by
  exact ⟨⟨rfl,by simpa using hf⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (fun _ => rfl)) _).mpr hφ⟩

theorem kc_some_closed_l {n} (f : Term n) (φ : Formula 1 (n+1)) (hf : f.freeSupport = [])
    (hφ : φ.FreeClosed) : (kc_some_m f φ).FreeClosed := by
  exact ⟨⟨rfl,by simpa using hf⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (fun _ => rfl)) _).mpr hφ⟩

end YesMetaZFC.SetTheory.Pmax
