import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.Model.SetTheory.Reflection.SkolemImage
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 蓝图沿满成员嵌入的绝对性 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (z : M.Models ZF) (zN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "I" => kp_pair_l (ZF.modelsKP z)
local_alias "K" => kp_pair_l (ZF.modelsKP zN)
include ei ef

/-- 原内部拼接及补全图可以逐条目运输。公式真值只读其实际有限支撑，
    因而目标中新出现的完整赋值不影响这一步。 -/
theorem image_mc_truth_l {ω c X R B u n a p s m l F r : M.Domain}
    (hw : M.IsOmega ω) (hwN : N.IsOmega (e ω)) (src : Smdl_d I c X R)
    (hB : M.MemberSubset B X) (hu : M.mem u X) (hn : M.mem n ω) (hm : M.mem m ω)
    (hp : M.IsSetFunctionFromTo I p m B) (hs : M.IsSetFunctionFromTo I s n X)
    (code : Sformula_d I ω a l F r) :
    Mc_truth_d I ω c X B u n a p s ↔ Mc_truth_d K (e ω) (e c) (e X) (e B) (e u) (e n) (e a) (e p) (e s) := by
  let kp := ZF.modelsKP z
  let kN := ZF.modelsKP zN
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair kp) zN.1
  obtain_dep ⟨k,q,hk,add,qf,pre,tail⟩ := ZF.fseq_join_l I z hw hn hm hs (hp.mono_target_l I hB)
  obtain_dep ⟨f,fill,ff⟩ := senv_fill_exists_l I z (ω := ω) qf hu
  have qN := image_function_l (hEN := zN.1) (hPN := KP.exists_pair kN) e ei ef qf
  have pN := image_function_l (hEN := zN.1) (hPN := KP.exists_pair kN) e ei ef hp
  have tailN : Fs_tail_d K (e n) (e m) (e q) (e p) := by
    refine ⟨pN.1.1,fun i x => ⟨?_,?_⟩⟩
    · intro ix
      obtain_dep ⟨j,y,jy,rfl,rfl⟩ := (image_entries_l e ef hp.1.1 i x).mp ix
      obtain_dep ⟨jm,k,add,kx⟩ := (tail.2 j y).mp jy
      exact ⟨em.mpr jm,e k,image_nat_add_l z zN e ei ef hw (hw.transitive kp m hm j jm) add,(entry k y q).mp kx⟩
    · rintro ⟨im,k,ka,kx⟩
      obtain ⟨j,jm,rfl⟩ := (ef m i).mp im
      obtain_dep ⟨k₀,y,k₀y,ek,rfl⟩ := (image_entries_l e ef qf.1.1 k x).mp kx
      obtain_dep ⟨b,ab,_⟩ := ZF.ordinalAddition_existsUnique z I n ((hw.members_areOrdinals kp m hm).mem jm)
      obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique zN K (e n)
        ((hwN.members_areOrdinals kN (e m) (em.mpr hm)).mem (em.mpr jm))
      have eq := ei (ek.trans ((unique k ka).trans
        (unique (e b) (image_nat_add_l z zN e ei ef hw (hw.transitive kp m hm j jm) ab)).symm))
      subst k₀
      exact (entry j y p).mp ((tail.2 j y).mpr ⟨jm,b,ab,k₀y⟩)
  have fillN := ssk_fill_image_l e ei ef kp kN qf.1.1 fill
  have preN := image_restriction_l z zN e ei ef qf.1.1 pre
  have cs := image_smdl_l e ei ef kp kN src
  have prog := (image_sfm_l e ei ef z zN hw hwN).mp code.2.1
  have codeN : Sformula_d K (e ω) (e a) (e l) (e F) (e r) := ⟨image_kpair_l e ef code.1,prog,em.mpr code.2.2⟩
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace z I ω X
  obtain_dep ⟨E',hE'⟩ := ZF.exists_functionSpace zN K (e ω) (e X)
  exact (mc_truth_decode_l I z hw hm hp hk add qf pre tail fill).trans
    ((satisfies_decode_l I z.1 src code hE).trans
      ((image_ssat_l e ei ef z zN hw hwN code.2.1 code.2.2 hE hE' ((hE f).mpr ff)).trans
        ((satisfies_decode_l K zN.1 cs codeN hE').symm.trans
          (mc_truth_decode_l K zN hwN (em.mpr hm) pN (em.mpr hk)
            (image_nat_add_l z zN e ei ef hw hm add) qN preN tailN fillN).symm)))

theorem bp_inc_image_l {A n s : M.Domain} (hs : M.IsSetFunctionFromTo I s n A)
    (hn : M.IsOrdinal n) (hA : ∀ a, M.mem a A → M.IsOrdinal a) :
    M.IsIncreasingOrdinalSequence I s n ↔ N.IsIncreasingOrdinalSequence K (e s) (e n) := by
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zN.1
  have hsN := image_function_l (hEN := zN.1) (hPN := KP.exists_pair (ZF.modelsKP zN)) e ei ef hs
  constructor
  · intro inc
    refine ⟨⟨⟨(image_ordinal_kp_iff_l e ei ef (ZF.modelsKP z) (ZF.modelsKP zN)).mp hn,hsN.1,hsN.2.1⟩,?_⟩,?_⟩
    · intro i _ x ix
      obtain_dep ⟨j,y,jy,_,rfl⟩ := (image_entries_l e ef hs.1.1 i x).mp ix
      exact (image_ordinal_kp_iff_l e ei ef (ZF.modelsKP z) (ZF.modelsKP zN)).mp (hA y (hs.output_mem_of_pairMember jy))
    · intro i hi j hj ij x y ix jy
      obtain_dep ⟨a,c,ac,rfl,rfl⟩ := (image_entries_l e ef hs.1.1 i x).mp ix
      obtain_dep ⟨b,d,bd,rfl,rfl⟩ := (image_entries_l e ef hs.1.1 j y).mp jy
      exact em.mpr (inc.2 a (em.mp hi) b (em.mp hj) (em.mp ij) c d ac bd)
  · intro inc
    exact ⟨⟨⟨hn,hs.1,hs.2.1⟩,fun _ _ x ix => hA x (hs.output_mem_of_pairMember ix)⟩,
      fun i hi j hj ij x y ix jy => em.mp (inc.2 (e i) (em.mpr hi) (e j) (em.mpr hj) (em.mpr ij) (e x) (e y)
        ((entry i x s).mp ix) ((entry j y s).mp jy))⟩

/-- 回拉目标全部内部有限参数图与序数元组，再运输原真值。不可分辨性与蓝图逐码相等
    一起保持，结论无需对整个环境假定初等性或外部标准 ω。 -/
theorem bp_full_image_l {ω κ δ c X R B u H J D C Q S P T A F g : M.Domain}
    (hw : M.IsOmega ω) (hwN : N.IsOmega (e ω))
    (src : Smdl_d I c X R) (hB : M.MemberSubset B X) (hu : M.mem u X)
    (ord : M.IsOrdinal κ) (hHκ : M.MemberSubset H κ) (hHX : M.MemberSubset H X)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B u C Q S P T J A F)
    (bp : Bp_set_d I ω c X B u H J D) (ind : Mc_indiscernible_d I ω c X B u H)
    (en : M.IsSetFunctionFromTo I g δ H) (inc : M.IsIncreasingOrdinalSequence I g δ)
    (long : M.MemberSubset ω δ) :
    Bp_set_d K (e ω) (e c) (e X) (e B) (e u) (e H) (e J) (e D) ∧
      Mc_indiscernible_d K (e ω) (e c) (e X) (e B) (e u) (e H) := by
  let kp := ZF.modelsKP z
  let kN := ZF.modelsKP zN
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have fn {a b f} (h : M.IsSetFunctionFromTo I f a b) : N.IsSetFunctionFromTo K (e f) (e a) (e b) :=
    image_function_l (hEN := zN.1) (hPN := KP.exists_pair kN) e ei ef h
  have indN : Mc_indiscernible_d K (e ω) (e c) (e X) (e B) (e u) (e H) := by
    intro a l F r n m p s t ha hn hm hp hs ht si ti
    have codes := image_scode_l e ei ef z zN hw hwN family.codes
    obtain ⟨a₀,ha₀,rfl⟩ := (ef C a).mp ((codes a).mpr ⟨l,F,r,ha⟩)
    obtain_dep ⟨l₀,F₀,r₀,code⟩ := (family.codes a₀).mp ha₀
    obtain_dep ⟨n₀,s₀,hn₀,sf,rfl,rfl⟩ := image_finite_function_pull_l z zN e ei ef hw hwN hn (fn0_function_l kN hs)
    obtain_dep ⟨n₁,t₀,_,tf,ne,rfl⟩ := image_finite_function_pull_l z zN e ei ef hw hwN hn (fn0_function_l kN ht)
    have eqn : n₁ = n₀ := ei ne
    subst n₁
    obtain_dep ⟨m₀,p₀,hm₀,pf,rfl,rfl⟩ := image_finite_function_pull_l z zN e ei ef hw hwN hm (fn0_function_l kN hp)
    have no := hw.members_areOrdinals kp n₀ hn₀
    have ho x (hx : M.mem x H) := ord.mem (hHκ x hx)
    have si₀ := (bp_inc_image_l z zN e ei ef sf no ho).mpr si
    have ti₀ := (bp_inc_image_l z zN e ei ef tf no ho).mpr ti
    have read {s} (hf : M.IsSetFunctionFromTo I s n₀ H) :=
      image_mc_truth_l z zN e ei ef hw hwN src hB hu hn₀ hm₀ pf (hf.mono_target_l I hHX) code
    exact (read sf).symm.trans ((ind a₀ l₀ F₀ r₀ n₀ m₀ p₀ s₀ t₀ code hn₀ hm₀ (fn0_of_function_l kp pf)
      (fn0_of_function_l kp sf) (fn0_of_function_l kp tf) si₀ ti₀).trans (read tf))
  obtain_dep ⟨D',bp'⟩ := bp_exists_l K zN (e ω) (e c) (e X) (e B) (e u) (e H) (e J)
  have same j (hj : M.mem j J) : M.mem j D ↔ N.mem (e j) D' := by
    obtain_dep ⟨v,hv,p,hp,jp⟩ := (family.domain j).mp hj
    obtain_dep ⟨a,ha,n,hn,av⟩ := (family.labels v).mp hv
    obtain_dep ⟨l,F,r,code⟩ := (family.codes a).mp ha
    obtain_dep ⟨m,hm,pf⟩ := (family.params p).mp hp
    have no := hw.members_areOrdinals kp n hn
    obtain_dep ⟨L,s,_,sub,_,sf,si⟩ := bp_initial_exists_l I z no
      (fun i hi => long i (hw.transitive kp n hn i hi)) en inc
    have sh := sf.1.1.mono_target_l I sub
    have siN := (bp_inc_image_l z zN e ei ef sh no (fun x hx => ord.mem (hHκ x hx))).mp si
    have codeN : Sformula_d K (e ω) (e a) (e l) (e F) (e r) := ⟨image_kpair_l e ef code.1,
      (image_sfm_l e ei ef z zN hw hwN).mp code.2.1,em.mpr code.2.2⟩
    exact (bp.read_l I ind hj ⟨v,av,jp⟩ code hn hm (fn0_of_function_l kp pf) (fn0_of_function_l kp sh) si).trans
      ((image_mc_truth_l z zN e ei ef hw hwN src hB hu hn hm pf (sh.mono_target_l I hHX) code).trans
        (bp'.read_l K indN (em.mpr hj) ⟨e v,image_kpair_l e ef av,image_kpair_l e ef jp⟩ codeN
          (em.mpr hn) (em.mpr hm) (fn0_of_function_l kN (fn pf)) (fn0_of_function_l kN (fn sh)) siN).symm)
  have eq : e D = D' := by
    apply zN.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := (ef D y).mp hy
      exact (same j ((bp j).mp hj).1).mp hj
    · intro hy
      obtain ⟨j,hj,rfl⟩ := (ef J y).mp ((bp' y).mp hy).1
      exact em.mpr ((same j hj).mpr hy)
  exact ⟨eq.symm ▸ bp',indN⟩

end YesMetaZFC.SetTheory.Internal
