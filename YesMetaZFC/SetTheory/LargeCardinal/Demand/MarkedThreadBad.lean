import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedThreadLimit

/-! # 同一个坏枝实码排除整塔的共同线程 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 固定一个坏枝实码后，只检验见证词在该实码处的逐项下降。 -/
set_predicate Td_bad_eval_d / td_bad_eval_m (l Y γ r a) in M using Z.1 :=
  ⟪Fn0_d(l,Y,a) ∧
    (∀ i ∈ l, ∀ x ∈ Y, rd_entry0_sat_l(i,x,a) → ∃ b ∈ γ, rd_entry0_sat_l(r,b,x)) ∧
    (∀ i ∈ l, ∀ j ∈ l, i ∈ j → ∀ x ∈ Y, ∀ y ∈ Y, ∀ b ∈ γ, ∀ c ∈ γ,
      rd_entry0_sat_l(i,x,a) → rd_entry0_sat_l(j,y,a) →
        rd_entry0_sat_l(r,b,x) → rd_entry0_sat_l(r,c,y) → c ∈ b)⟫

private set_predicate Td_bad_tests_d / td_bad_tests_m (H Y γ r l B) in M using Z.1 :=
  ⟪∀ a, a ∈ B ↔ a ∈ H ∧ Td_bad_eval_d(l,Y,γ,r,a)⟫

/-- 属于坏枝的实码出现在其每个前缀所读取的全部定义域。 -/
theoremₛ Td_seed_section_d.bad_eval_l
    {D e F θ S A J Y γ h s l C K R a r} {μ}
    (sec : Td_seed_section_d Z μ.Y J s l Y C K γ R)
    (seeds : Td_seed_table_d Z D e F θ S A J μ)
    (hs : M.MemberSubset s h) (hb : M.mem h D) (hr : Rd_entry_d h r e) (aR : M.mem a R) :
    Td_bad_eval_d l Y γ r a := by
  let kp := ZF.modelsKP Z
  have r_in i B (ib : Rd_entry_d i B K) : M.mem r B := by
    obtain_dep ⟨_,k,t,w,f,ki,ft,ts,tw,wf⟩ := (sec.domain i B).mp ib
    obtain_dep ⟨_,_,B₀,f₀,_,_,wf₀,fiber⟩ := seeds.read t w tw
    have eq := (kpair_injective_l M wf₀ wf).1
    exact eq ▸ (fiber.1 r).mpr ⟨h,hb,fun a ha => hs a (ts a ha),hr⟩
  obtain_dep ⟨fn,fiber,drop⟩ := (sec.members a).mp aR
  have f := fn0_function_l kp fn
  refine ⟨fn,?_,?_⟩
  · intro i ni x xY ix
    obtain_dep ⟨B,bC,iB⟩ := sec.domains.2.2 i ni
    exact (fiber i ni B bC x xY iB ix).2.1 r (r_in i B iB)
  · intro i ni j nj ij x xY y yY b bγ c cγ ix jy rb rc
    obtain_dep ⟨B,bC,jB⟩ := sec.domains.2.2 j nj
    obtain_dep ⟨b',_,rb',lt⟩ := drop i ni j nj ij B bC x xY y yY jB ix jy r (r_in j B jB) c cγ rc
    obtain_dep ⟨A,aC,iA⟩ := sec.domains.2.2 i ni
    have f := fn0_function_l kp (fiber i ni A aC x xY iA ix)
    exact f.1.2 r b' b rb' rb ▸ lt

/-- 若任意有限前缀都在同一实码处通过下降检验，实际整枝会产生序数下降列。 -/
theoremₛ Td_seed_alphabet_d.bad_eval_false_l {ω J γ W Y H f r}
    (letters : Td_seed_alphabet_d Z ω J γ W Y H) (hw : M.IsOmega ω)
    (ff : M.IsSetFunctionFromTo I f ω Y)
    (with_prefix : ∀ n, M.mem n ω → ∃ a, Td_bad_eval_d n Y γ r a ∧ M.MemberSubset a f) : False := by
  let kp := ZF.modelsKP Z
  have eval {a : M.Domain} (aY : M.mem a Y) : ∃ B, Fn0_d B γ a := by
    obtain_dep ⟨s,w,B,f,_,_,fn⟩ := (letters.read a).mp aY
    exact ⟨B,fn⟩
  have push {a n x} (sub : M.MemberSubset a f) (nx : Rd_entry_d n x a) : Rd_entry_d n x f :=
    nx.elim fun p h => ⟨p,h.1,sub p h.2⟩
  obtainₛ G, fg, reads := ⟪n ∈ ω ↦ b ∈ γ | ∃ x ∈ Y, Rd_entry_d(n, x, f) ∧ Rd_entry_d(r, b, x)⟫ using I
  case total =>
    intro n nw
    obtain_dep ⟨m,s,mw⟩ := hw.1.2 n nw
    obtain_dep ⟨a,⟨fn,all,_⟩,af⟩ := with_prefix m mw
    obtain_dep ⟨x,xY,nx⟩ := fn.2.1 n s.predecessor_mem
    obtain_dep ⟨b,_,rb⟩ := all n s.predecessor_mem x xY nx
    exact ⟨b,⟨x,xY,push af nx,rb⟩⟩
  case unique =>
    intro n _ b c hb hc
    obtain_dep ⟨x,xY,nx,rb⟩ := hb
    obtain_dep ⟨y,_,ny,rc⟩ := hc
    have e := ff.1.2 n x y nx ny
    obtain_dep ⟨D,fn⟩ := eval xY
    exact (fn0_function_l kp fn).1.2 r b c rb (e.symm ▸ rc)
  case bound =>
    intro n b _ hb
    obtain_dep ⟨x,xY,_,rb⟩ := hb
    obtain_dep ⟨D,fn⟩ := eval xY
    exact (fn.bound_l rb).2
  obtain_dep ⟨E,wf,edges⟩ := wf_membership_l Z γ
  refine_balance [wf_no_desc_l, fn0_of_function_l]
  intro n m b c nm nb mc
  obtain_dep ⟨x,xY,nx,rb⟩ := ((reads n b).mp nb).2
  obtain_dep ⟨y,yY,my,rc⟩ := ((reads m c).mp mc).2
  obtain_dep ⟨l,ml,lw⟩ := hw.1.2 m (fg.input_mem_of_pairMember mc)
  obtain_dep ⟨a,⟨fn,_,drop⟩,af⟩ := with_prefix l lw
  have nl := (ml n).mpr (.inl nm.predecessor_mem)
  obtain_dep ⟨x',_,nx'⟩ := fn.2.1 n nl
  obtain_dep ⟨y',_,my'⟩ := fn.2.1 m ml.predecessor_mem
  have xeq := ff.1.2 n x' x (push af nx') nx
  have yeq := ff.1.2 m y' y (push af my') my
  have bg := fg.output_mem_of_pairMember nb
  have cg := fg.output_mem_of_pairMember mc
  exact (edges c b).mpr ⟨cg,bg,
    drop n nl m ml.predecessor_mem nm.predecessor_mem x xY y yY b bg c cg (xeq ▸ nx') (yeq ▸ my') rb rc⟩

/-- 坏标记枝本身的实码在每一个有限纤维定义域中。对应的测度一测试
    构成实际序列，任何共同线程都会在该实码处给出实际序数下降图。 -/
theoremₛ Td_seed_table_d.thread_bad_l
    {ω o L D e F θ S A₀ J Y H W γ Gₘ U₀ Uₚ χ h P} {μ}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters)
    (bad : Td_bad_marks_d Z ω L D μ) (mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T)
    (hw) (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (pool : Td_measure_pool_d Z ω χ o L μ.Y J Y γ S Gₘ U₀ Uₚ) (hb) :
    ¬ Td_thread_complete_d Z ω o μ.Y Y H h Gₘ U₀ := by
  classical
  intro complete
  let kp := ZF.modelsKP Z
  obtain_dep ⟨fh,path⟩ := bad.path h hb
  obtain_dep ⟨r,_,hr⟩ := code.1.2.2 h hb
  obtainₛ C, power := ⟪𝒫(H)⟫
  have existsTest l : ∃ B, Td_bad_tests_d H Y γ r l B := by
    obtainₛ B, sep := ⟪a ∈ H | Td_bad_eval_d(l, Y, γ, r, a)⟫
    exact ⟨B,sep⟩
  obtainₛ A, fa, rows := ⟪l ∈ ω ↦ B ∈ C | Td_bad_tests_d(H, Y, γ, r, l, B)⟫ using I
  case unique =>
    exact fun n _ Q R hQ hR => Z.1.eq_of_same_members Q R fun x => (hQ x).trans
      ((hR x).symm)
  case bound => exact fun n Q _ hQ => (power Q).mpr (fun x hx => ((hQ x).mp hx).1)
  have read {l Q} (lQ : Rd_entry_d l Q A) : Td_bad_tests_d H Y γ r l Q :=
    ((rows l Q).mp lQ).2
  have large : Td_thread_large_d o μ.Y h Gₘ U₀ A := by
    intro n Q nQ
    have nw := fa.input_mem_of_pairMember nQ
    by_cases kn : n = o
    · subst n
      obtain_dep ⟨D₀,sp,ultra,_⟩ := pool.zero
      have eq := Z.1.eq_of_same_members Q D₀ fun a => (read nQ a).trans
        ⟨fun h => (sp a).mpr (fn0_function_l kp h.2.1),fun h => by
          have f := (sp a).mp h
          exact ⟨(letters.words a).mpr ⟨o,nw,f⟩,fn0_of_function_l kp f,
            fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩⟩
      exact .inl ⟨rfl,eq.symm ▸ ultra.1.2.1⟩
    · have ne : ∃ x, M.mem x n := by
        apply Classical.byContradiction
        intro no
        exact kn (Z.1.eq_of_same_members n o fun x => iff_of_false (fun h => no ⟨x,h⟩) (empty x))
      obtain_dep ⟨m,mw,mn⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ne
      obtain_dep ⟨s,sT,sh⟩ := (tree_branch_l I Z hw mark.words fh).mp path n nw
      have fs := sh.isSetFunctionFromTo fh (hw.transitive kp n nw)
      have hs := (ds_restrict_iff_l I fs fh.1).mp sh
      have sd := (seeds.domain s).mpr ⟨sT,m,n,mn,fn0_of_function_l kp fs⟩
      obtain_dep ⟨U,_,sU⟩ := pool.function.2.2 s sd
      obtain_dep ⟨l,D₀,C₀,K,R,f₀,space,ultra,_,sec,rU⟩ := pool.measures s U sU
      have len := (fn0_function_l kp f₀).2.1.eq Z.1 fs.2.1
      subst l
      have step a (aR : M.mem a R) := sec.bad_eval_l Z seeds hs hb hr aR
      have rd : M.MemberSubset R Q := fun x hx => (read nQ x).mpr
        ⟨(letters.words x).mpr ⟨n,nw,fn0_function_l kp (step x hx).1⟩,step x hx⟩
      have qd : M.MemberSubset Q D₀ := fun x hx => (space x).mpr
        (fn0_function_l kp ((read nQ x).mp hx).2.1)
      exact .inr ⟨s,U,fn0_of_function_l kp fs,hs,sU,ultra.1.2.2.1 R Q rU rd qd⟩
  obtain_dep ⟨f,ff,thread⟩ := complete C A power (fn0_of_function_l kp fa) large
  have with_prefix n (nw : M.mem n ω) :
      ∃ a, Td_bad_eval_d n Y γ r a ∧ M.MemberSubset a f := by
    obtain_dep ⟨Q,_,nQ⟩ := fa.2.2 n nw
    obtain_dep ⟨a,aQ,af,sub⟩ := thread n Q nQ
    exact ⟨a,((read nQ a).mp aQ).2,sub⟩
  balance [letters.bad_eval_false_l]

end YesMetaZFC.SetTheory.LargeCardinal
