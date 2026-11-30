import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # KP 中的有界代表函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 把值不属于 A 的行换成同一个元素。图在 κ×A 内由 Δ₀ 分离给出。 -/
theorem il_bound_function_l (kp : M.Models KP) {κ X A f z : M.Domain}
    (hf : Fn0_d κ X f) (zA : M.mem z A) :
    ∃ g, Fn0_d κ A g ∧ ∀ i y, M.mem y A → Rd_entry_d i y f → Rd_entry_d i y g := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kp κ A
  let ρ : Env M 4 := ⟨fun j => [z,f,A,κ].get j,fun _ => κ⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (.disj (rd_entry0_m (.bound 1) .newest (.bound 4))
          (.conj (.neg (Formula.existsMem (.bound 5) (rd_entry0_m (.bound 2) .newest (.bound 5))))
            (Formula.extensionalEq .newest (.bound 3))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.disj (rd_entry0_delta_l ..) (.conj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.atom _ _ _))))) }
  let good (i y : M.Domain) := Rd_entry_d i y f ∨ (¬ (∃ a, M.mem a A ∧ Rd_entry_d i a f) ∧ y = z)
  have read p : φ.toUnarySchema.denote ρ p ↔
      ∃ i, M.mem i κ ∧ ∃ y, M.mem y A ∧ KPair_d M p i y ∧ good i y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,kpair0_sat_l kp.1,rd_entry0_sat_l kp.1,
      Formula.satisfies_extensionalEq_iff_eq kp.1]
    rfl
  obtain ⟨g,sep⟩ := KP.separation_exists_d kp φ ρ P
  have graph i y : Rd_entry_d i y g ↔ M.mem i κ ∧ M.mem y A ∧ good i y := by
    constructor
    · rintro ⟨p,hp,hg⟩
      obtain ⟨a,ha,b,hb,pair,h⟩ := (read p).mp ((sep p).mp hg).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair hp
      exact ⟨ha,hb,h⟩
    · rintro ⟨hi,hy,h⟩
      obtain ⟨p,hp⟩ := (kp_pair_l kp).total i y
      exact ⟨p,hp,(sep p).mpr ⟨(prod p).mpr ⟨i,hi,y,hy,hp⟩,(read p).mpr ⟨i,hi,y,hy,hp,h⟩⟩⟩
  refine ⟨g,⟨?_,?_,?_⟩,fun i y hy iy => (graph i y).mpr ⟨(hf.bound_l iy).1,hy,.inl iy⟩⟩
  · intro p hp
    exact (prod p).mp ((sep p).mp hp).1
  · intro i hi
    classical
    by_cases h : ∃ y, M.mem y A ∧ Rd_entry_d i y f
    · obtain ⟨y,hy,iy⟩ := h
      exact ⟨y,hy,(graph i y).mpr ⟨hi,hy,.inl iy⟩⟩
    · exact ⟨z,zA,(graph i z).mpr ⟨hi,zA,.inr ⟨h,rfl⟩⟩⟩
  · intro i _ a ha b hb ia ib
    rcases ((graph i a).mp ia).2.2 with h | ⟨no,eq⟩
    · rcases ((graph i b).mp ib).2.2 with k | ⟨no,_⟩
      · exact (fn0_function_l kp hf).1.2 i a b h k
      · exact (no ⟨a,ha,h⟩).elim
    · rcases ((graph i b).mp ib).2.2 with k | ⟨_,eq'⟩
      · exact (no ⟨b,hb,k⟩).elim
      · exact eq.trans eq'.symm

section
variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {c N R : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (tr : M.TransitiveSet N)
include Z src tr
local notation "L[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) (And.left (And.right (And.left h)))

private theorem il_function_image_l (κ A f : (L[Z,src]).Domain) :
    Fn0_d κ A f ↔ Fn0_d κ.val A.val f.val := by
  let ρ : Env L[Z,src] 3 := ⟨fun j => [κ,A,f].get j,fun _ => f⟩
  let a : Term 3 := .bound 0
  let b : Term 3 := .bound 1
  let g : Term 3 := .bound 2
  exact (fn0_sat_l (smem_ext_l I src.1 src.2 tr Z.1) ρ a b g).symm.trans
    ((smem_delta_image_l I src tr (fn0_delta_l a b g) ρ).trans (fn0_sat_l Z.1 _ a b g))

private theorem il_entry_image_l (x y f : (L[Z,src]).Domain) :
    Rd_entry_d x y f ↔ Rd_entry_d x.val y.val f.val := by
  let ρ : Env L[Z,src] 3 := ⟨fun j => [x,y,f].get j,fun _ => f⟩
  let a : Term 3 := .bound 0
  let b : Term 3 := .bound 1
  let g : Term 3 := .bound 2
  exact (rd_entry0_sat_l (smem_ext_l I src.1 src.2 tr Z.1) ρ a b g).symm.trans
    ((smem_delta_image_l I src tr (rd_entry0_delta_l a b g) ρ).trans (rd_entry0_sat_l Z.1 _ a b g))

/-- 有界替换的实际图属于大模型，且保持原来已落在小模型的全部行。 -/
theorem il_bound_member_l (kp : (L[Z,src]).Models KP) {κ A f z : M.Domain}
    (kN : M.mem κ N) (aN : M.mem A N) (fN : M.mem f N)
    (hf : Fn0_d κ N f) (zA : M.mem z A) :
    ∃ g, M.mem g N ∧ Fn0_d κ A g ∧ ∀ i y, M.mem y A → Rd_entry_d i y f → Rd_entry_d i y g := by
  let k : (L[Z,src]).Domain := ⟨κ,kN⟩
  let a : (L[Z,src]).Domain := ⟨A,aN⟩
  let F : (L[Z,src]).Domain := ⟨f,fN⟩
  let v : (L[Z,src]).Domain := ⟨z,tr A aN z zA⟩
  -- 实际值域由两次并集界定，故它本身有大模型内部的有界容器。
  obtain ⟨B,ub⟩ := KP.exists_union kp F
  obtain ⟨C,uc⟩ := KP.exists_union kp B
  have fC : Fn0_d κ C.val f := hf.retarget_l (fun i y iy => by
    have yN := (hf.bound_l iy).2
    obtain ⟨p,hp,pf⟩ := iy
    obtain ⟨_,q,_,pair,hpq⟩ := hp
    have hq := (hpq q).mpr (.inr rfl)
    have pN := tr f fN p pf
    have qN := tr p pN q hq
    let p' : (L[Z,src]).Domain := ⟨p,pN⟩
    let q' : (L[Z,src]).Domain := ⟨q,qN⟩
    let y' : (L[Z,src]).Domain := ⟨y,yN⟩
    have mp := smem_member_l I src.1 src.2
    exact (mp y' C).mp ((uc y').mpr ⟨q',(ub q').mpr ⟨p',(mp p' F).mpr pf,(mp q' p').mpr hq⟩,
      (mp y' q').mpr (pair y |>.mpr (.inr rfl))⟩))
  obtain ⟨g,fn,agree⟩ := il_bound_function_l kp ((il_function_image_l Z src tr k C F).mpr fC)
    ((smem_member_l I src.1 src.2 v a).mpr zA)
  refine ⟨g.val,g.property,(il_function_image_l Z src tr k a g).mp fn,fun i y hy iy => ?_⟩
  let i' : (L[Z,src]).Domain := ⟨i,tr κ kN i (hf.bound_l iy).1⟩
  let y' : (L[Z,src]).Domain := ⟨y,tr A aN y hy⟩
  exact (il_entry_image_l Z src tr i' y' g).mp
    (agree i' y' ((smem_member_l I src.1 src.2 y' a).mpr hy) ((il_entry_image_l Z src tr i' y' F).mpr iy))

/-- 常值代表在原传递源内部由 κ 与一元集的积给出。 -/
theorem il_const_member_l (kp : (L[Z,src]).Models KP) {κ x A : M.Domain}
    (kN : M.mem κ N) (xN : M.mem x N) (xA : M.mem x A) :
    ∃ f, M.mem f N ∧ Fn0_d κ A f ∧ ∀ i, M.mem i κ → Rd_entry_d i x f := by
  let k : (L[Z,src]).Domain := ⟨κ,kN⟩
  let a : (L[Z,src]).Domain := ⟨x,xN⟩
  obtain ⟨s,sing⟩ := KP.exists_singleton kp a
  obtain ⟨f,prod⟩ := KP.kprod_exists_l kp k s
  have row i : (L[Z,src]).mem i k → Rd_entry_d i a f := by
    intro hi
    obtain ⟨p,hp⟩ := (kp_pair_l kp).total i a
    exact ⟨p,hp,(prod p).mpr ⟨i,hi,a,(sing a).mpr rfl,hp⟩⟩
  have fn : Fn0_d k s f := ⟨fun p h => (prod p).mp h,
    fun i hi => ⟨a,(sing a).mpr rfl,row i hi⟩,
    fun _ _ x hx y hy _ _ => ((sing x).mp hx).trans ((sing y).mp hy).symm⟩
  have single y (hy : M.mem y s.val) : y = x := by
    let y' : (L[Z,src]).Domain := ⟨y,tr s.val s.property y hy⟩
    exact congrArg Subtype.val ((sing y').mp ((smem_member_l I src.1 src.2 y' s).mpr hy))
  refine ⟨f.val,f.property,((il_function_image_l Z src tr k s f).mp fn).mono_target_l
    (fun y hy => (single y hy).symm ▸ xA),fun i hi => ?_⟩
  let i' : (L[Z,src]).Domain := ⟨i,tr κ kN i hi⟩
  exact (il_entry_image_l Z src tr i' a f).mp (row i' ((smem_member_l I src.1 src.2 i' k).mpr hi))

end

end YesMetaZFC.SetTheory.Pmax
