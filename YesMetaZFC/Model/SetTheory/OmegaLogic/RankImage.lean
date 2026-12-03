import YesMetaZFC.Model.SetTheory.OmegaLogic.Rank
import YesMetaZFC.Model.SetTheory.Embedding.Reflect
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! # 共同秩层的 Ω 真值

成员满的像保留地面程序。目标的任意完整赋值只在程序的有限支撑上起作用，
在该支撑上可以选取源赋值。因此同一秩层上的内部理论及句码真值双向一致。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (z : M.Models ZF) (Z : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
local notation "I" => kp_pair_l (ZF.modelsKP z)
local notation "J" => kp_pair_l (ZF.modelsKP Z)
include inj full

/-- 两边的实际秩层由同一成员满像对应时，整个内部理论的满足关系保持。 -/
theorem ol_rank_image_l {ω α X T : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I α X) (target : V_d J (e α) (e X)) :
    Ol_rank_d I ω α T ↔ Ol_rank_d J (e ω) (e α) (e T) := by
  classical
  by_cases ne : ∃ x, M.mem x X
  · let kp := ZF.modelsKP z
    let kN := ZF.modelsKP Z
    have eω := image_omega_l (hEN := Z.1) e inj full z (fun _ => KP.mem_minimal_exists_d kN) hw
      (fun A => KP.difference_exists_d kN A (e ω))
    obtain ⟨c,R,mdl,rel⟩ := smdl_membership_l I z ne
    have sm : Smem_d I c X R := ⟨mdl,rel⟩
    have sm' := image_smem_l e inj full kp kN sm
    obtain ⟨A,space⟩ := ZF.exists_functionSpace z I ω X
    obtain ⟨B,space'⟩ := ZF.exists_functionSpace Z J (e ω) (e X)
    have mem {x y} := image_member_l e inj full (a := x) (b := y)
    have fn {f} (hf : M.mem f A) : N.mem (e f) B := (space' _).mpr
      (image_function_l (hEN := Z.1) (hPN := KP.exists_pair kN) e inj full ((space f).mp hf))
    have truth {a n F k : M.Domain} (fa : Sformula_d I ω a n F k) :
        Sformula_d J (e ω) (e a) (e n) (e F) (e k) ∧
        ((∀ f, M.mem f A → Satisfies_d I ω c a f) ↔
          ∀ g, N.mem g B → Satisfies_d J (e ω) (e c) (e a) g) := by
      have pg := (YesMetaZFC.SetTheory.Internal.image_sfm_l e inj full z Z hw eω).mp fa.2.1
      have code : Sformula_d J (e ω) (e a) (e n) (e F) (e k) :=
        ⟨image_kpair_l e full fa.1,pg,mem.mpr fa.2.2⟩
      have old f := satisfies_decode_l I z.1 (f := f) mdl fa space
      have new f := satisfies_decode_l J Z.1 (f := f) sm'.1 code space'
      have fixed f (hf : M.mem f A) := image_ssat_l e inj full z Z (R := R) hw eω fa.2.1 fa.2.2 space space' hf
      refine ⟨code,⟨?_,?_⟩⟩
      · intro all g hg
        obtain ⟨b,bω,bd⟩ := sbound_exists_l I z hw fa.2.1
        obtain ⟨f,hf,agree⟩ := image_assignment_l e inj full z Z hw eω bω ne ((space' g).mp hg)
        have bf := (space f).mpr hf
        have sub := eω.transitive kN (e b) (mem.mpr bω)
        have bd' := image_sbound_l e inj full z Z eω fa.2.1 bω bd
        exact (new g).mpr ((ssat_spaces_l J Z pg bd' space' space' sub sub (mem.mpr fa.2.2) hg (fn bf) agree).mpr
          ((fixed f bf).mp ((old f).mp (all f bf))))
      · intro all f hf
        exact (old f).mpr ((fixed f hf).mpr ((new (e f)).mp (all _ (fn hf))))
    have pull a (ha : ∃ n F k, Sformula_d J (e ω) (e a) n F k) : ∃ n F k, Sformula_d I ω a n F k := by
      obtain ⟨n,F,k,h⟩ := ha
      obtain ⟨G,r,code,eg,er⟩ := image_kpair_pull_l kp Z.1 e inj full h.1
      obtain ⟨m,_,em⟩ := (full ω n).mp h.2.1.1
      subst n F k
      exact ⟨m,G,r,code,(YesMetaZFC.SetTheory.Internal.image_sfm_l e inj full z Z hw eω).mpr h.2.1,mem.mp h.2.2⟩
    rw [ol_rank_codes_l I z hw rank sm space, ol_rank_codes_l J Z eω target sm' space']
    constructor
    · intro all a ha
      obtain ⟨b,hb,rfl⟩ := (full T a).mp ha
      obtain ⟨⟨n,F,k,fb⟩,sat⟩ := all b hb
      exact ⟨⟨e n,e F,e k,(truth fb).1⟩,(truth fb).2.mp sat⟩
    · intro all a ha
      obtain ⟨code,sat⟩ := all (e a) (mem.mpr ha)
      obtain ⟨n,F,k,fa⟩ := pull a code
      exact ⟨⟨n,F,k,fa⟩,(truth fa).2.mpr sat⟩
  · have empty : ¬ ∃ x, N.mem x (e X) := fun ⟨x,hx⟩ => ne ((full X x).mp hx |>.imp fun _ h => h.1)
    exact iff_of_false (fun ⟨A,_,_,r,sm,_⟩ => ne (ZF.v_unique_l I z r rank ▸ sm.1.2.1))
      (fun ⟨A,_,_,r,sm,_⟩ => empty (ZF.v_unique_l J Z r target ▸ sm.1.2.1))

/-- 同一成员满像也保持单个内部句码的秩层真值。 -/
theorem ol_sentence_image_l {ω α X a : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I α X) (target : V_d J (e α) (e X)) :
    Ol_sentence_d I ω α a ↔ Ol_sentence_d J (e ω) (e α) (e a) := by
  obtain ⟨T,ht⟩ := KP.exists_singleton (ZF.modelsKP z) a
  have ht' x : N.mem x (e T) ↔ x = e a := ⟨fun h => by
    obtain ⟨b,hb,rfl⟩ := (full T x).mp h
    exact congrArg e ((ht b).mp hb),fun eq => eq.symm ▸ (full T _).mpr ⟨a,(ht a).mpr rfl,rfl⟩⟩
  let eqM : Ol_sentence_d I ω α a ↔ Ol_rank_d I ω α T :=
    ⟨fun ⟨S,hs,r⟩ => z.1.eq_of_same_members S T (fun x => (hs x).trans (ht x).symm) ▸ r,fun r => ⟨T,ht,r⟩⟩
  let eqN : Ol_sentence_d J (e ω) (e α) (e a) ↔ Ol_rank_d J (e ω) (e α) (e T) :=
    ⟨fun ⟨S,hs,r⟩ => Z.1.eq_of_same_members S (e T) (fun x => (hs x).trans (ht' x).symm) ▸ r,fun r => ⟨e T,ht',r⟩⟩
  exact eqM.trans ((ol_rank_image_l z Z e inj full hw rank target).trans eqN.symm)

end YesMetaZFC.SetTheory.OmegaLogic
