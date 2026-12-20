import YesMetaZFC.Model.SetTheory.Internal.DefinableInterpretation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 名字所用的底层语言

原层的有界公式直接编成内部指令。用带有限标号的有序对区分原元素、旧名字和
新截面。标号只描述这一轮的构造，名字的构造轮数仍可为模型中的任意自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}

variable (e : Extensional M) (n : Nat) in
/-- 标号和值都在底层，故可由底层结构直接读出。 -/
set_predicate Ra_tag_d / ra_tag_m (X p x) in M using e,n :=
  ⟪∃ z ∈ X, num0_sat_l(z) ∧ kpair0_sat_l(p,z,x)⟫

theoremₛ Ra_tag_d.unique_l (k : M.Models KP) {n m} {X p x y : M.Domain}
    (a : Ra_tag_d n X p x) (b : Ra_tag_d m X p y) : n = m ∧ x = y := by
  obtain_dep ⟨_,_,hz,h⟩ := a
  obtain_dep ⟨_,_,hw,g⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h g
  exact ⟨num_injective_l k hz hw,rfl⟩

/-- 非空且对 rud 封闭的集合容纳每个固定的有限标号。 -/
theoremₛ Rd_closed_d.numeral_l (k : M.Models KP) {X a} (cl : Rd_closed_d X) (az : M.mem a X) (n : Nat) :
    ∃ z, M.mem z X ∧ Num_d n z := by
  induction n with
  | zero =>
    obtain_dep ⟨z,zx,diff⟩ := cl.exists_l k .diff az az az
    exact ⟨z,zx,fun t h => ((diff t).mp h).2 ((diff t).mp h).1⟩
  | succ n ih =>
    obtain_dep ⟨z,zx,num⟩ := ih
    obtainₛ y,hy := ⟪succₛ(z)⟫
    exact ⟨y,rd_succ_closed_l k cl zx hy,z,num,hy⟩

theoremₛ Rd_closed_d.pair_l (k : M.Models KP) {X x y} (cl : Rd_closed_d X)
    (xx : M.mem x X) (yx : M.mem y X) : ∃ p, M.mem p X ∧ KPair_d M p x y := by
  obtain_dep ⟨p,h⟩ := (kp_pair_l k).total x y
  exact ⟨p,cl .opair x y x xx yx xx p (rd_opair_value_l k.1 h),h⟩

theoremₛ Rd_closed_d.tag_l (k : M.Models KP) {X x} (cl : Rd_closed_d X)
    (n : Nat) (hx : M.mem x X) : ∃ p, M.mem p X ∧ Ra_tag_d n X p x := by
  obtain_dep ⟨z,zx,hz⟩ := cl.numeral_l k hx n
  obtain_dep ⟨p,px,pair⟩ := cl.pair_l k zx hx
  exact ⟨p,px,z,zx,hz,pair⟩

section
variable (Z : M.Models ZF) {b : Idf_base_m I} {c A : M.Domain}
  (tr : M.TransitiveSet b.X) (hs : Spred_d I c b.X A b.R) {d : Nat}
include Z tr hs

omit tr in
/-- 可以直接插入带谓词语言的固定模板。 -/
theoremₛ ra_idf_template_l {P : (Fin d → M.Domain) → Prop} (φ : Formula 1 d) (cl : φ.FreeClosed)
    (spec : ∀ ρ : Env (smdl_structure_l I (R := b.R) hs.1.2.1) d,
      Formula.satisfies ρ φ ↔ P (fun i => (ρ.bound i).val)) : b.defines P := by
  intro m G old s v ok
  obtain_dep ⟨l,H,t,add,comp⟩ := sfm_template_l I Z b.omega old.program
    φ cl v ok.1 (fun i => (ok.2.2.2 i).1)
  refine ⟨l,H,t,add,fun f fe x hx => ?_⟩
  obtain_dep ⟨u,ux⟩ := hs.1.2.1
  let ρ : Env (smdl_structure_l I (R := b.R) hs.1.2.1) d :=
    ⟨fun i => ⟨x i,((b.space f).mp fe).output_mem_of_pairMember (hx i)⟩,fun _ => ⟨u,ux⟩⟩
  exact (comp _ _ hs.1.2.1 _ b.space f fe ρ hx).trans (spec ρ)

theoremₛ ra_idf_delta_l {P : (Fin d → M.Domain) → Prop} (φ : Formula 1 d)
    (cl : φ.FreeClosed) (hd : φ.IsDelta0) (spec : ∀ ρ : Env M d, Formula.satisfies ρ φ ↔ P ρ.bound) :
    b.defines P :=
  ra_idf_template_l Z hs (pr_base_m φ) (pr_base_closed_l _ cl)
    (fun ρ => (pr_base_sat_l I (ZF.modelsKP Z) hs tr ρ φ hd).trans (spec _))

theoremₛ ra_idf_kpair_l (p i j : Fin d) :
    b.defines (fun x => KPair_d M (x p) (x i) (x j)) :=
  ra_idf_delta_l Z tr hs (kpair0_m (.bound p) (.bound i) (.bound j))
    (kpair0_m_freeClosed _ _ _ rfl rfl rfl) (kpair0_delta_l ..)
    (fun ρ => kpair0_sat_l Z.1 ρ (.bound p) (.bound i) (.bound j))

theoremₛ ra_idf_mem_l (i j : Fin d) :
    b.defines (fun x => M.mem (x i) (x j)) :=
  ra_idf_delta_l Z tr hs (.mem (.bound i) (.bound j)) ⟨rfl,rfl⟩ (.mem ..) (fun _ => Iff.rfl)

theoremₛ ra_idf_tag_l (n) (p i : Fin d) :
    b.defines (fun x => Ra_tag_d n b.X (x p) (x i)) := by
  have num : b.defines (fun x : Fin (d+1) → M.Domain => Num_d n (x 0)) :=
    ra_idf_delta_l Z tr hs (num0_m n .newest) (num0_closed_l n _ rfl)
      (num0_delta_l ..) (fun ρ => num0_sat_l Z.1 n ρ .newest)
  have pair := ra_idf_kpair_l Z (b := b) tr hs p.succ 0 i.succ
  exact (num.and_l Z pair).ex_l Z

theoremₛ ra_idf_triple_l (p i j k : Fin d) :
    b.defines (fun x => Rd_triple_d (x p) (x i) (x j) (x k)) :=
  ra_idf_delta_l Z tr hs (rd_triple0_m (.bound p) (.bound i) (.bound j) (.bound k))
    (by
      simp -implicitDefEqProofs [rd_triple0_m]
      exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩) (rd_triple0_delta_l ..)
    (fun ρ => rd_triple0_sat_l Z.1 ρ (.bound p) (.bound i) (.bound j) (.bound k))

theoremₛ ra_idf_quad_l (p i j k l : Fin d) :
    b.defines (fun x => Rd_quad_d (x p) (x i) (x j) (x k) (x l)) := by
  have pair := ra_idf_kpair_l Z (b := b) tr hs 0 k.succ l.succ
  have triple := ra_idf_triple_l Z (b := b) tr hs p.succ i.succ j.succ 0
  refine ((pair.and_l Z triple).ex_l Z).congr_l ?_
  intro x hx
  refine ⟨fun ⟨q,_,kl,t⟩ => ⟨q,kl,t⟩,?_⟩
  rintro ⟨q,kl,r,jq,ir⟩
  exact ⟨q,(jq.mem_l M tr (ir.mem_l M tr (hx p)).2).2,kl,r,jq,ir⟩

end
end YesMetaZFC.SetTheory.InnerModel
