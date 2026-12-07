import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedThreadBad

/-! # 全部有限标记的实际下降纤维表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Td_section_code_d / td_section_code_m (L J s l Y C K γ R) in M using Z.1 :=
  ⟪Fn0_d(l,C,K) ∧
    (∀ n B, rd_entry0_sat_l(n,B,K) ↔ n ∈ l ∧ td_seed_domain_sat_l(L,J,s,n,B)) ∧
    ∀ a, a ∈ R ↔ td_seed_test_sat_l(l,Y,C,K,γ,a)⟫

private theorem td_section_code_l {L J s l Y C K γ R : M.Domain} :
    Td_section_code_d L J s l Y C K γ R ↔ Td_seed_section_d Z L J s l Y C K γ R :=
  ⟨fun ⟨f,d,m⟩ => ⟨fn0_function_l (ZF.modelsKP Z) f,d,m⟩,fun h =>
    ⟨fn0_of_function_l (ZF.modelsKP Z) h.domains,h.domain,h.members⟩⟩

private set_predicate Td_fiber_row_d / td_fiber_row_m (o L J Y γ F U₀ s R) in M using Z.1 :=
  ⟪∃ l C K, Fn0_d(l,L,s) ∧ Td_section_code_d(L,J,s,l,Y,C,K,γ,R) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(l,o) ∧ R ∈ U₀) ∨
      ∃ U, rd_entry0_sat_l(s,U,F) ∧ R ∈ U)⟫

structure Td_fiber_table_d (o L J Y H γ T F U₀ C G : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I G T C
  power : M.IsPowerSetOf C H
  section_at : ∀ s R, Rd_entry_d s R G → ∃ l P K,
    Fn0_d l L s ∧ Td_seed_section_d Z L J s l Y P K γ R ∧
    ((l = o ∧ M.mem R U₀) ∨ ∃ U, Rd_entry_d s U F ∧ M.mem R U)

/-- 同一张表包含零维全纤维及所有非空标记的下降纤维。 -/
theorem Td_seed_table_d.fiber_table_l
    {ω o L D e F θ S A J Y H W γ Gₘ U₀ Uₚ χ : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T) (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x o)
    (pool : Td_measure_pool_d Z ω χ o L μ.Y J Y γ S Gₘ U₀ Uₚ) (CM : M.Models ZFC) :
    ∃ C G, Td_fiber_table_d Z o μ.Y J Y H γ μ.T Gₘ U₀ C G := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 7 := ⟨fun i => [U₀,Gₘ,γ,Y,J,μ.Y,o].get i,fun _ => o⟩
  let φ : BinarySchema 7 := {code := closedₛ (td_fiber_row_m (.bound 8) (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat s R : φ.denote ρ s R ↔ Td_fiber_row_d o μ.Y J Y γ Gₘ U₀ s R :=
    readₛ td_fiber_row_sat_l Z Z ..
  obtain_dep ⟨P,G,fn,rows⟩ := ZFC.collect_choice_l I CM φ ρ μ.T (by
    intro s st
    obtain_dep ⟨n,nw,fs⟩ := (mark.words s).mp (mark.tree.1 s st)
    classical
    by_cases eq : n = o
    · subst n
      obtain_dep ⟨D₀,space,ultra,_⟩ := pool.zero
      have sec : Td_seed_section_d Z μ.Y J s o Y o o γ D₀ := by
        refine ⟨ds_empty_fun_l I empty,fun i B => ⟨?_,fun h => (empty i h.1).elim⟩,?_⟩
        · rintro ⟨p,_,hp⟩
          exact (empty p hp).elim
        · intro a
          exact (space a).trans
            ⟨fun f => ⟨fn0_of_function_l kp f,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩,
              fun h => fn0_function_l kp h.1⟩
      exact ⟨D₀,(sat s D₀).mpr ⟨o,o,o,fn0_of_function_l kp fs,(td_section_code_l Z).mpr sec,
        .inl ⟨rfl,ultra.1.2.1⟩⟩⟩
    · have ne : ∃ k, M.mem k n := by
        apply Classical.byContradiction
        intro no
        exact eq (Z.1.eq_of_same_members n o fun x => iff_of_false (fun h => no ⟨x,h⟩) (empty x))
      obtain_dep ⟨k,_,kn⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
      have sd := (seeds.domain s).mpr ⟨st,k,n,kn,fn0_of_function_l kp fs⟩
      obtain_dep ⟨U,_,sU⟩ := pool.function.2.2 s sd
      obtain_dep ⟨l,_,P,K,R,fl,_,_,_,sec,rU⟩ := pool.measures s U sU
      exact ⟨R,(sat s R).mpr ⟨l,P,K,fl,(td_section_code_l Z).mpr sec,.inr ⟨U,sU,rU⟩⟩⟩)
  have read s R (sR : Rd_entry_d s R G) := (sat s R).mp (rows s R sR)
  obtain_dep ⟨C,power⟩ := ZF.exists_powerSet Z H
  refine ⟨C,G,⟨fn.1,fn.2.1,?_⟩,power,?_⟩
  · intro s st
    obtain_dep ⟨R,_,sR⟩ := fn.2.2 s st
    obtain_dep ⟨l,P,K,fs,sc,_⟩ := read s R sR
    obtain_dep ⟨k,kw,f⟩ := (mark.words s).mp (mark.tree.1 s st)
    have lw := (f.2.1.eq Z.1 (fn0_function_l kp fs).2.1) ▸ kw
    have sec := (td_section_code_l Z).mp sc
    exact ⟨R,(power R).mpr (fun a ha => (letters.words a).mpr
      ⟨l,lw,fn0_function_l kp ((sec.members a).mp ha).1⟩),sR⟩
  · intro s R sR
    obtain_dep ⟨l,P,K,fs,sc,h⟩ := read s R sR
    exact_pack ⟨l,P,K,fs,(td_section_code_l Z).mp sc,h⟩

/-- 剪去后续标记，只会删除后续定义域和比较。 -/
theorem Td_seed_section_d.prefix_l
    {L J s t l k Y C K D H γ R S a b : M.Domain}
    (fs : Fn0_d l L s) (ft : Fn0_d k L t)
    (st : M.MemberSubset s t) (ab : M.MemberSubset a b) (fa : Fn0_d l Y a)
    (sec : Td_seed_section_d Z L J s l Y C K γ R)
    (late : Td_seed_section_d Z L J t k Y D H γ S) (bs : M.mem b S) : M.mem a R := by
  have lt i (il : M.mem i l) : M.mem i k := by
    obtain_dep ⟨x,_,ix⟩ := fs.2.1 i il
    exact (ft.bound_l (ix.elim fun p hp => ⟨p,hp.1,st p hp.2⟩)).1
  have rows i B (iB : Rd_entry_d i B K) : M.mem B D ∧ Rd_entry_d i B H := by
    obtain_dep ⟨il,n,r,w,f,ns,fr,rs,rw,wf⟩ := (sec.domain i B).mp iB
    have hit := (late.domain i B).mpr ⟨lt i il,n,r,w,f,ns,fr,fun p hp => st p (rs p hp),rw,wf⟩
    exact ⟨late.domains.output_mem_of_pairMember hit,hit⟩
  have push {i x} (ix : Rd_entry_d i x a) : Rd_entry_d i x b :=
    ix.elim fun p hp => ⟨p,hp.1,ab p hp.2⟩
  obtain_dep ⟨_,fib,drop⟩ := (late.members b).mp bs
  refine (sec.members a).mpr ⟨fa,?_,?_⟩
  · intro i il B _ x xY iB ix
    obtain_dep ⟨bd,ih⟩ := rows i B iB
    exact fib i (lt i il) B bd x xY ih (push ix)
  · intro i il j jl ij B _ x xY y yY jB ix jy
    obtain_dep ⟨bd,jh⟩ := rows j B jB
    exact drop i (lt i il) j (lt j jl) ij B bd x xY y yY jh (push ix) (push jy)

/-- 实际整枝逐层落在标记所选的纤维。 -/
noncomputable def Td_fiber_thread_d (ω L Y G h f : M.Domain) : Prop :=
  ∀ n, M.mem n ω → ∀ s R, Fn0_d n L s → M.MemberSubset s h → Rd_entry_d s R G →
    ∃ a, M.mem a R ∧ Fn0_d n Y a ∧ M.MemberSubset a f

private set_predicate Td_fiber_read_d / td_fiber_read_m (L h G n R) in M using Z.1 :=
  ⟪∃ s, Fn0_d(n,L,s) ∧ s ⊆ h ∧ rd_entry0_sat_l(s,R,G)⟫

/-- 完备塔在实际下降纤维表上给出一条共同枝。 -/
theorem Td_fiber_table_d.thread_l {ω o L J Y H γ T F U₀ C G h B : M.Domain}
    (tab : Td_fiber_table_d Z o L J Y H γ T F U₀ C G)
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω L B)
    (fh : M.IsSetFunctionFromTo I h ω L) (path : Branch_d B T h)
    (complete : Td_thread_complete_d Z ω o L Y H h F U₀) :
    ∃ f, M.IsSetFunctionFromTo I f ω Y ∧ Td_fiber_thread_d ω L Y G h f := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [G,h,L].get i,fun _ => h⟩
  let φ : BinarySchema 3 := {code := closedₛ td_fiber_read_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n R : φ.denote ρ n R ↔ Td_fiber_read_d L h G n R := readₛ td_fiber_read_sat_l Z ..
  have unique n R S (r : φ.denote ρ n R) (s : φ.denote ρ n S) : R = S := by
    obtain_dep ⟨a,fa,ah,aR⟩ := (sat n R).mp r
    obtain_dep ⟨b,fb,bh,bS⟩ := (sat n S).mp s
    have a₀ := (ds_restrict_iff_l I (fn0_function_l kp fa) fh.1).mpr ah
    have b₀ := (ds_restrict_iff_l I (fn0_function_l kp fb) fh.1).mpr bh
    exact tab.function.1.2 a R S aR ((a₀.eq Z.1 b₀).symm ▸ bS)
  obtain_dep ⟨A,fa,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := C)
    (fun n nw => by
      obtain_dep ⟨a,aT,r⟩ := (tree_branch_l I Z hw space fh).mp path n nw
      have fn := r.isSetFunctionFromTo fh (hw.transitive kp n nw)
      obtain_dep ⟨R,_,ar⟩ := tab.function.2.2 a aT
      exact ⟨R,(sat n R).mpr ⟨a,fn0_of_function_l kp fn,(ds_restrict_iff_l I fn fh.1).mp r,ar⟩⟩)
    (fun n _ R S => unique n R S)
    (fun n R _ hr => by
      obtain_dep ⟨a,_,_,ar⟩ := (sat n R).mp hr
      exact tab.function.output_mem_of_pairMember ar)
  have large : Td_thread_large_d o L h F U₀ A := by
    intro n R nr
    obtain_dep ⟨s,fs,sh,sr⟩ := (sat n R).mp ((read n R).mp nr).2
    obtain_dep ⟨l,_,_,fs',_,big⟩ := tab.section_at s R sr
    have eq := (fn0_function_l kp fs').2.1.eq Z.1 (fn0_function_l kp fs).2.1
    rcases big with ⟨lo,rU⟩ | ⟨U,sU,rU⟩
    · exact .inl ⟨eq.symm.trans lo,rU⟩
    · exact .inr ⟨s,U,fs,sh,sU,rU⟩
  obtain_dep ⟨f,ff,thread⟩ := complete C A tab.power (fn0_of_function_l kp fa) large
  exact ⟨f,ff,fun n nw s R fs sh sr => thread n R ((read n R).mpr ⟨nw,(sat n R).mpr ⟨s,fs,sh,sr⟩⟩)⟩

/-- 下降纤维的实际分支排除坏标记。 -/
theorem Td_fiber_table_d.not_bad_l
    {ω o D e F θ S A J Y W H γ T Gₘ U₀ C G h f P B : M.Domain} {μ : Td_mark_context_m M}
    (tab : Td_fiber_table_d Z o μ.Y J Y H γ T Gₘ U₀ C G)
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω μ.Y B) (code : M.IsSetInjectionFromTo I e D P)
    (fh : M.IsSetFunctionFromTo I h ω μ.Y) (path : Branch_d B T h)
    (ff : M.IsSetFunctionFromTo I f ω Y) (thread : Td_fiber_thread_d ω μ.Y Y G h f) :
    ¬ M.mem h D := by
  intro hb
  let kp := ZF.modelsKP Z
  obtain_dep ⟨r,_,hr⟩ := code.1.2.2 h hb
  apply letters.bad_eval_false_l Z hw ff (r := r)
  intro n nw
  obtain_dep ⟨s,sT,sr⟩ := (tree_branch_l I Z hw space fh).mp path n nw
  have fs := sr.isSetFunctionFromTo fh (hw.transitive kp n nw)
  have sh := (ds_restrict_iff_l I fs fh.1).mp sr
  obtain_dep ⟨R,_,sR⟩ := tab.function.2.2 s sT
  obtain_dep ⟨l,_,_,fs',sec,_⟩ := tab.section_at s R sR
  have ln := (fn0_function_l kp fs').2.1.eq Z.1 fs.2.1
  subst l
  obtain_dep ⟨a,aR,_,af⟩ := thread n nw s R (fn0_of_function_l kp fs) sh sR
  exact ⟨a,sec.bad_eval_l Z seeds sh hb hr aR,af⟩

end YesMetaZFC.SetTheory.LargeCardinal
