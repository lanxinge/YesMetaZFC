import YesMetaZFC.SetTheory.Descriptive.Coding.RelationCode
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

section _merged_0_HCRealIndex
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
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 自然数方块的完整规范次序坍塌，值域仍是同一 ω。 -/
theorem kc_natural_square_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ P J, M.IsCartesianProduct I P ω ω ∧ Oc_square_d ω P ω J := by
  have ow := hw.isOrdinal kp
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨η,h,sq⟩ := oc_square_exists_l Z ow prod
  have sub : M.MemberSubset η ω := by
    intro k hk
    obtain_dep ⟨p,hp,pk⟩ := sq.2.2.2.2.1 k hk
    obtain_dep ⟨i,iw,j,jw,pair⟩ := (prod p).mp hp
    exact oc_pair_natural_l I Z hw iw jw ((sq.codes_l Z i j k).mpr ⟨p,hp,pair,pk⟩).1
  have ηeq : η = ω := Z.1.eq_of_same_members _ _ fun k => ⟨sub k,fun kw => by
    obtain_dep ⟨i,step,iw⟩ := hw.1.2 k kw
    obtain_dep ⟨p,pair⟩ := (I).total i i
    have pP := (prod p).mpr ⟨i,iw,i,iw,pair⟩
    obtain_dep ⟨d,dη,pd⟩ := sq.2.2.2.1.2.1 p pP
    exact sq.2.2.1.transitive d dη k (oc_pair_left_bound_l I Z hw iw iw
      ((sq.codes_l Z i i d).mpr ⟨p,pP,pair,pd⟩).1 k step.predecessor_mem)⟩
  exact ⟨P,h,prod,ηeq ▸ sq⟩

theorem kc_index_exists_l {ω : M.Domain} (hw : M.IsOmega ω) : ∃ f g, Kc_index_d I ω f g := by
  obtain_dep ⟨P,h,prod,sq⟩ := kc_natural_square_l Z hw
  have bij : M.IsSetBijectionFromTo I h P ω := by
    refine ⟨⟨fn0_function_l kp sq.2.2.2.1,?_⟩,sq.2.2.2.2.1⟩
    intro p q k pk qk
    have pP := (sq.2.2.2.1.bound_l pk).1
    have qP := (sq.2.2.2.1.bound_l qk).1
    obtain_dep ⟨i,_,j,_,pij⟩ := (prod p).mp pP
    obtain_dep ⟨a,_,b,_,qab⟩ := (prod q).mp qP
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ((sq.codes_l Z i j k).mpr ⟨p,pP,pij,pk⟩).1
      ((sq.codes_l Z a b k).mpr ⟨q,qP,qab,qk⟩).1
    exact kpair_unique_l M Z.1 pij qab
  obtain_dep ⟨e,eb,read⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨a,left⟩ := tp_left_l I Z prod
  obtain_dep ⟨f,ff,fc⟩ := ZF.fseq_compose_l I Z left.1 eb.1.1
  obtain_dep ⟨g,gg,gc⟩ := tp_right_l I Z prod eb.1.1
  refine ⟨f,g,fn0_of_function_l kp ff,fn0_of_function_l kp gg,fun k i j => ⟨?_,?_⟩⟩
  · rintro ⟨ki,kj⟩
    obtain_dep ⟨p,kp₀,pi⟩ := (fc.2 k i).mp ki
    obtain_dep ⟨pP,v,piv⟩ := (left.2 p i).mp pi
    obtain_dep ⟨q,u,kq,quj⟩ := (gc k j).mp kj
    have eq := eb.1.1.1.2 k q p kq kp₀
    change q = p at eq
    subst q
    have pair : KPair_d M p i j := (kpair_injective_l M piv quj).2 ▸ piv
    exact ⟨ff.output_mem_of_pairMember ki,gg.output_mem_of_pairMember kj,
      ((sq.codes_l Z i j k).mpr ⟨p,pP,pair,(read k p).mp kp₀⟩).1⟩
  · rintro ⟨iw,jw,code⟩
    obtain_dep ⟨p,pP,pair,pk⟩ := (sq.codes_l Z i j k).mp ⟨code,oc_pair_natural_l I Z hw iw jw code⟩
    have ke := (read k p).mpr pk
    exact ⟨(fc.2 k i).mpr ⟨p,ke,(left.2 p i).mpr ⟨pP,j,pair⟩⟩,(gc k j).mpr ⟨p,i,ke,pair⟩⟩

/-- 实数图的全部 Kuratowski 坐标恰好枚举内部自然数。 -/
theorem kc_digits_l {ω f i : M.Domain} (ff : Fn0_d ω ω f) :
    M.mem i ω ↔ ∃ p, M.mem p f ∧ ∃ t, M.mem t p ∧ M.mem i t := by
  constructor
  · intro iw
    obtain_dep ⟨y,_,p,code,pf⟩ := ff.2.1 i iw
    obtain_dep ⟨t,tp,it⟩ := (kpair_union_l M code i).mpr (.inl rfl)
    exact ⟨p,pf,t,tp,it⟩
  · rintro ⟨p,pf,t,tp,it⟩
    obtain_dep ⟨a,aw,b,bw,ab⟩ := ff.1 p pf
    exact ((kpair_union_l M ab i).mp ⟨t,tp,it⟩).elim (fun e => e.symm ▸ aw) (fun e => e.symm ▸ bw)

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 通过实际实数图给自然数量词提供纯有界的语法。 -/
noncomputable def kc_all_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
  Formula.forallMem f (Formula.forallMem .newest (Formula.forallMem .newest
    (φ.bind (Fin.cases .newest (fun i => .bound i.succ.succ.succ)))))

noncomputable def kc_some_m {n} (f : Term n) (φ : Formula 1 (n+1)) : Formula 1 n :=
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
end _merged_0_HCRealIndex

section _merged_1_HCRealRelation
/-! # 由实际实数读取任意内部可数关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Kc_bit_d / kc_bit_m (f g b i j) in M :=
  ⟪∃ p ∈ f, ∃ t ∈ p, ∃ k ∈ t, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
    ∃ q ∈ b, ∃ s ∈ q, ∃ v ∈ s, kpair0_sat_l(q,k,v) ∧ KP.succ0_sat_l(v,k)⟫

theorem kc_bit_delta_l {n} (f g b i j : Term n) : (kc_bit_m f g b i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (KP.succ0_delta_l ..)))))))))

theorem kc_bit_rows_l {f g b i j : M.Domain} :
    Kc_bit_d f g b i j ↔ ∃ k, Rd_entry_d k i f ∧ Rd_entry_d k j g ∧
      ∃ v, M.SuccessorOf v k ∧ Rd_entry_d k v b := by
  constructor
  · rintro ⟨_,_,_,_,k,_,ki,kj,q,qb,s,sq,v,vs,pair,succ⟩
    exact_pack ⟨k,ki,kj,v,succ,q,pair,qb⟩
  · rintro ⟨k,ki,kj,v,succ,q,pair,qb⟩
    obtain_dep ⟨p,pair',pf⟩ := ki
    obtain_dep ⟨t,tp,kt⟩ := (kpair_union_l M pair' k).mpr (.inl rfl)
    obtain_dep ⟨s,sq,vs⟩ := (kpair_union_l M pair v).mpr (.inr rfl)
    exact_pack ⟨p,pf,t,tp,k,kt,⟨p,pair',pf⟩,kj,q,qb,s,sq,v,vs,pair,succ⟩

theorem kc_bit_read_l {I : kpair_convention_l.Interpretation M} {ω f g b U : M.Domain}
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b) (read : Bc_edges_d I ω b U) (i j : M.Domain) :
    Kc_bit_d f g b i j ↔ Rd_entry_d i j U := by
  rw [kc_bit_rows_l,read i j]
  constructor
  · rintro ⟨k,ki,kj,v,sv,kv⟩
    obtain_dep ⟨iw,jw,code⟩ := (index.read k i j).mp ⟨ki,kj⟩
    exact_pack ⟨iw,jw,k,(real.bound_l kv).1,v,(real.bound_l kv).2,code,sv,kv⟩
  · rintro ⟨iw,jw,k,_,v,_,code,sv,kv⟩
    obtain_dep ⟨ki,kj⟩ := (index.read k i j).mpr ⟨iw,jw,code⟩
    exact_pack ⟨k,ki,kj,v,sv,kv⟩

/-- 对角线给出载体，非对角线给出带端点检查的实际边。 -/
set_predicate Kc_edge_d / kc_edge_m (f g b i j) in M :=
  ⟪Kc_bit_d(f,g,b,i,i) ∧ Kc_bit_d(f,g,b,j,j) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Kc_bit_d(f,g,b,i,j)⟫

theorem kc_edge_delta_l {n} (f g b i j : Term n) : (kc_edge_m f g b i j).IsDelta0 :=
  .conj (kc_bit_delta_l ..) (.conj (kc_bit_delta_l ..)
    (.conj (.neg (.atom _ _ _)) (kc_bit_delta_l ..)))

theorem kc_bit_closed_l {n} (f g b i j : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hi : i.freeSupport = []) (hj : j.freeSupport = []) :
    (kc_bit_m f g b i j).FreeClosed := by
  simp -implicitDefEqProofs [kc_bit_m,rd_entry0_m,kpair0_m,pair0_m,KP.succ0_m,Definitional.Formula.FreeClosed,
    hf,hg,hb,hi,hj]

theorem kc_edge_closed_l {n} (f g b i j : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hi : i.freeSupport = []) (hj : j.freeSupport = []) :
    (kc_edge_m f g b i j).FreeClosed :=
  ⟨kc_bit_closed_l _ _ _ _ _ hf hg hb hi hi,kc_bit_closed_l _ _ _ _ _ hf hg hb hj hj,
    Fin.cases hi (Fin.cases hj (fun i => Fin.elim0 i)),kc_bit_closed_l _ _ _ _ _ hf hg hb hi hj⟩

structure Kc_rel_d (f g b D R : M.Domain) : Prop where
  carrier : ∀ i, M.mem i D ↔ Kc_bit_d f g b i i
  edges : ∀ i j, Rd_entry_d i j R ↔ Kc_edge_d f g b i j

theorem Kc_rel_d.of_wo_l {kp : M.Models KP} {ω f g b D R : M.Domain}
    (index : Kc_index_d (kp_pair_l kp) ω f g) (real : Fn0_d ω ω b)
    (h : Wo_read_d (kp_pair_l kp) ω b D R) :
    M.IsSetRelationOn (kp_pair_l kp) R D ∧ M.MemberSubset D ω ∧ Kc_rel_d f g b D R := by
  obtain_dep ⟨U,_,read,diag,rel,edges⟩ := h
  have bit := kc_bit_read_l index real read
  have carrier i := (diag i).trans (bit i i).symm
  refine ⟨⟨rel,fun i j ij => ⟨((edges i j).mp ij).1,((edges i j).mp ij).2.1⟩⟩,
    fun i hi => ((read i i).mp ((diag i).mp hi)).1,carrier,fun i j => ?_⟩
  exact (edges i j).trans (and_congr (carrier i) (and_congr (carrier j) (and_congr Iff.rfl (bit i j).symm)))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意实数先解为实际关系；良基、外延与根的检查独立于解码。 -/
theorem kc_relation_decode_l {ω f g b : M.Domain} (hw : M.IsOmega ω)
    (index : Kc_index_d I ω f g) (real : Fn0_d ω ω b) :
    ∃ D R, M.IsSetRelationOn I R D ∧ M.MemberSubset D ω ∧ Kc_rel_d f g b D R := by
  obtain_dep ⟨D,R,h⟩ := wo_decode_l Z hw b
  exact ⟨D,R,Kc_rel_d.of_wo_l index real h⟩

/-- 任意实际可数无自环关系由同一语法读回，重用原规范二值编码。 -/
theorem kc_relation_encode_l {ω f g D R : M.Domain} (hw : M.IsOmega ω)
    (index : Kc_index_d I ω f g) (sub : M.MemberSubset D ω) (rel : M.IsSetRelationOn I R D)
    (irrefl : ∀ i, M.mem i D → ¬ Rd_entry_d i i R) :
    ∃ b, Bc_binary_d ω b ∧ Kc_rel_d f g b D R := by
  obtain_dep ⟨b,binary,h⟩ := wo_encode_l Z hw sub rel irrefl
  exact ⟨b,binary,(Kc_rel_d.of_wo_l index binary.1 h).2.2⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HCRealRelation
