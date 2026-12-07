import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedSeedSequence

/-! # 每个真实有限标记词的下降纤维在共同根秩层内 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 第 n 个定义域来自长度 n＋1 的真实前缀。 -/
set_predicate Td_seed_domain_d / td_seed_domain_m (Y J s n B) in M using Z.1 :=
  ⟪∃ k r u f, KP.succ0_sat_l(k,n) ∧ Fn0_d(k,Y,r) ∧ r ⊆ s ∧
    rd_entry0_sat_l(r,u,J) ∧ kpair0_sat_l(u,B,f)⟫

/-- 定义域表、支撑、长度与序数界确定纤维检验。所有较早与较晚坐标均比较。 -/
set_predicate Td_seed_test_d / td_seed_test_m (l U C K γ a) in M using Z.1 :=
  ⟪Fn0_d(l,U,a) ∧
    (∀ i ∈ l, ∀ B ∈ C, ∀ x ∈ U,
      rd_entry0_sat_l(i,B,K) → rd_entry0_sat_l(i,x,a) → Fn0_d(B,γ,x)) ∧
    (∀ i ∈ l, ∀ j ∈ l, i ∈ j → ∀ B ∈ C, ∀ x ∈ U, ∀ y ∈ U,
      rd_entry0_sat_l(j,B,K) → rd_entry0_sat_l(i,x,a) → rd_entry0_sat_l(j,y,a) →
      ∀ r ∈ B, ∀ b ∈ γ, rd_entry0_sat_l(r,b,y) → ∃ c ∈ γ, rd_entry0_sat_l(r,c,x) ∧ b ∈ c)⟫

theorem td_seed_test_delta_l {n} (l U C K γ a : Term n) :
    (td_seed_test_m l U C K γ a).IsDelta0 := by
  unfold td_seed_test_m
  refine .conj (fn0_delta_l ..) (.conj ?_ ?_)
  · exact .forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (fn0_delta_l ..)))))
  · refine .forallMem _ (.forallMem _ (.imp (.mem ..) ?_))
    refine .forallMem _ (.forallMem _ (.forallMem _ ?_))
    refine .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) ?_))
    exact .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))))

structure Td_seed_section_d (Y J s l U C K γ T : M.Domain) : Prop where
  domains : M.IsSetFunctionFromTo I K l C
  domain : ∀ n B, Rd_entry_d n B K ↔ M.mem n l ∧ Td_seed_domain_d Y J s n B
  members : ∀ a, M.mem a T ↔ Td_seed_test_d l U C K γ a

/-- 实际地面分离生成整张有限定义域表与下降纤维，两者都属于同一个根秩层。 -/
theorem Td_seed_table_d.section_l {ω D e P F θ S A J Y H η W γ s l : M.Domain}
    {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T) (hw : M.IsOmega ω)
    (code : M.IsSetInjectionFromTo I e D P) (power : M.IsPowerSetOf P ω)
    (rank : V_d I η W) (lim : M.IsLimitOrdinal η) (wη : M.mem ω η)
    (sT : M.mem s μ.T) (lw : M.mem l ω) (fs : M.IsSetFunctionFromTo I s l μ.Y) :
    ∃ C K T, M.IsPowerSetOf C P ∧ M.mem C W ∧ M.mem K W ∧ M.mem T W ∧
      Td_seed_section_d Z μ.Y J s l Y C K γ T := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨C,pc⟩ := ZF.exists_powerSet Z P
  have wW := ZF.v_ordinal_mem_l I Z rank wη
  have pW := v_power_mem_l I rank lim wW power
  have cW := v_power_mem_l I rank lim pW pc
  have ol := (hw.isOrdinal kp).mem lw
  have lW := ZF.v_ordinal_mem_l I Z rank (lim.1.transitive ω wη l lw)
  let ρ : Env M 3 := ⟨fun i => [s,J,μ.Y].get i,fun _ => s⟩
  let φ : BinarySchema 3 := {code := closedₛ td_seed_domain_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n B : φ.denote ρ n B ↔ Td_seed_domain_d μ.Y J s n B := readₛ td_seed_domain_sat_l Z ..
  obtain_dep ⟨K,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := l) (target := C)
    (fun n hn => by
      obtain_dep ⟨k,ns,kw⟩ := hw.1.2 n (hw.transitive kp l lw n hn)
      have kl : M.MemberSubset k l := fun x hx => ((ns x).mp hx).elim
        (fun xn => ol.transitive n hn x xn) (fun eq => (Z.1.eq_of_same_members x n eq).symm ▸ hn)
      obtain_dep ⟨r,rs⟩ := ZF.exists_restriction Z I s k
      have fr := rs.isSetFunctionFromTo fs kl
      have sub := (ds_restrict_iff_l I fr fs.1).mp rs
      have rt := mark.tree.2 s sT r ((mark.words r).mpr ⟨k,kw,fr⟩) sub
      obtain_dep ⟨u,_,ru⟩ := seeds.function.2.2 r ((seeds.domain r).mpr ⟨rt,n,k,ns,fn0_of_function_l kp fr⟩)
      obtain_dep ⟨_,_,B,f,_,_,pair,_⟩ := seeds.read r u ru
      exact ⟨B,(sat n B).mpr ⟨k,r,u,f,ns,fn0_of_function_l kp fr,sub,ru,pair⟩⟩)
    (fun n _ B B' hb hb' => by
      obtain_dep ⟨k,r,u,f,ns,fr,rs,ru,pair⟩ := (sat n B).mp hb
      obtain_dep ⟨k',r',u',f',ns',fr',rs',ru',pair'⟩ := (sat n B').mp hb'
      obtain rfl := ns.eq Z.1 ns'
      have rr := ((ds_restrict_iff_l I (fn0_function_l kp fr) fs.1).mpr rs).eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fr') fs.1).mpr rs')
      subst r'
      obtain rfl := seeds.function.1.2 r u u' ru ru'
      exact (kpair_injective_l M pair pair').1)
    (fun n B _ hb => by
      obtain_dep ⟨k,r,u,f,ns,fr,rs,ru,pair⟩ := (sat n B).mp hb
      obtain_dep ⟨_,_,B',f',_,_,pair',fiber⟩ := seeds.read r u ru
      have eq := (kpair_injective_l M pair pair').1
      exact (pc B).mpr (fun x hx => by
        obtain_dep ⟨h,_,_,hx'⟩ := (fiber.1 x).mp (eq ▸ hx)
        exact code.1.output_mem_of_pairMember hx'))
  obtain_dep ⟨X,px⟩ := ZF.exists_cartesianProduct Z I l C
  have xW := ZF.v_product_mem_l I Z rank lim lW cW px
  have kW := v_subset_mem_l I rank xW (fun x hx => by
    obtain_dep ⟨n,B,nb⟩ := fn.1.1 x hx
    exact (px x).mpr ⟨n,fn.input_mem_of_pairMember ⟨x,nb,hx⟩,B,fn.output_mem_of_pairMember ⟨x,nb,hx⟩,nb⟩)
  let ξ : Env M 5 := ⟨fun i => [γ,K,C,Y,l].get i,fun _ => γ⟩
  let χ : UnarySchema 5 := {code := closedₛ (td_seed_test_m (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have read a : χ.denote ξ a ↔ Td_seed_test_d l Y C K γ a := readₛ td_seed_test_sat_l Z ..
  obtain_dep ⟨T,sep⟩ := ZF.separation_exists_d Z χ ξ H
  have tW := v_subset_mem_l I rank letters.words_mem (fun x hx => ((sep x).mp hx).1)
  refine_pack ⟨C,K,T,pc,cW,kW,tW,fn,fun n B => (rows n B).trans (and_congr_right fun _ => sat n B),?_⟩
  intro a
  refine ((sep a).trans (and_congr_right fun _ => read a)).trans ⟨And.right,fun h => ?_⟩
  exact ⟨(letters.words a).mpr ⟨l,lw,fn0_function_l kp h.1⟩,h⟩

/-- 在末标记模型中读取原地面集中集的像，只需检查同一有界公式。 -/
theorem Td_seed_section_d.image_l
    {ω Y J s l U C K γ T c d W₀ W₁ R₀ R₁ g l' U' C' K' γ' T' : M.Domain}
    (sec : Td_seed_section_d Z Y J s l U C K γ T)
    (hw : M.IsOmega ω) (h₀ : M.TransitiveSet W₀) (h₁ : M.TransitiveSet W₁)
    (m₀ : Smem_d I c W₀ R₀) (m₁ : Smem_d I d W₁ R₁) (map : Smap_d I ω c d W₀ W₁ g)
    (ll : Rd_entry_d l l' g) (uu : Rd_entry_d U U' g) (cc : Rd_entry_d C C' g)
    (kk : Rd_entry_d K K' g) (gg : Rd_entry_d γ γ' g) (tt : Rd_entry_d T T' g) :
    ∀ a, M.mem a W₁ → (M.mem a T' ↔ Td_seed_test_d l' U' C' K' γ' a) := by
  let φ : Formula 1 7 := .iff (.mem .newest (.bound 1))
    (td_seed_test_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)
  let ρ : Env M 6 := ⟨fun i => [T,γ,K,C,U,l].get i,fun _ => l⟩
  let ξ : Env M 6 := ⟨fun i => [T',γ',K',C',U',l'].get i,fun _ => l'⟩
  have sat a : Formula.satisfies (ρ.push a) φ ↔ (M.mem a T ↔ Td_seed_test_d l U C K γ a) := by
    simp only [schema_read, φ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,td_seed_test_sat_l Z]
    rfl
  have sat' a : Formula.satisfies (ξ.push a) φ ↔ (M.mem a T' ↔ Td_seed_test_d l' U' C' K' γ' a) := by
    simp only [schema_read, φ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,td_seed_test_sat_l Z]
    rfl
  have cl : φ.FreeClosed :=
    ⟨⟨rfl,rfl⟩,td_seed_test_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  have same := map.forall_delta_l Z hw h₀ h₁ m₀ m₁ φ cl (.iff (.mem ..) (td_seed_test_delta_l ..))
    ρ ξ (Fin.cases tt (Fin.cases gg (Fin.cases kk (Fin.cases cc (Fin.cases uu (Fin.cases ll (fun i => Fin.elim0 i)))))))
  exact fun a ha => (sat' a).mp (same.mp (fun b _ => (sat b).mpr (sec.members b)) a ha)

/-- 有限定义域表由真实实数族组成，其长度、下标与每个值均沿根嵌入固定。 -/
theorem Td_seed_section_d.domains_fixed_l
    {ω Y J s l U C K γ T c d W₀ W₁ R₀ R₁ g κ L τ P C' : M.Domain}
    (sec : Td_seed_section_d Z Y J s l U C K γ T)
    (source : Ep_source_d I ω κ L W₀ R₀) (closed : Ec_closed_d τ W₀)
    (src : Smem_d I c W₀ R₀) (dst : Smem_d I d W₁ R₁)
    (tr : M.TransitiveSet W₁) (map : Smap_d I ω c d W₀ W₁ g)
    (lw : M.mem l ω) (kW : M.mem K W₀) (cc : Rd_entry_d C C' g)
    (pc : M.IsPowerSetOf C P) (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ) :
    Rd_entry_d K K g ∧ M.IsSetFunctionFromTo I K l C' := by
  have nat := map.natural_l Z source.omega source.transitive tr src dst source.omega_mem
  obtain_dep ⟨K',_,kk⟩ := map.1.1.2.2 K kW
  have old := fn0_of_function_l (ZF.modelsKP Z) sec.domains
  have new := (map.function_l Z source.omega source.transitive tr src dst (nat l lw) cc kk).mp old
  have eq := old.ext_l Z.1 new fun n hn => by
    obtain_dep ⟨B,bC,nB⟩ := sec.domains.2.2 n hn
    have bW := (rd_entry_transitive_l source.transitive kW nB).2
    have fix := ec_real_family_fixed_l Z source closed src dst tr map power size bW
      (fun r hr => (power r).mp ((pc B).mp bC r hr))
    exact ⟨B,nB,(map.entry_l Z source.omega source.transitive tr src dst
      (nat n (source.omega.transitive (ZF.modelsKP Z) l lw n hn)) fix kk).mp nB⟩
  exact ⟨eq.symm ▸ kk,fn0_function_l (ZF.modelsKP Z) (eq.symm ▸ new)⟩

/-- 实际种子列属于地面下降纤维沿同一根嵌入的像。 -/
theorem Td_seed_section_d.concentrates_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P τ γ S A₀ J Y Y₀ h
      T Q G E Λ H Q' G' s l K P₁ R a j X₁ A₁ π₁ z₁ W₁ α₁ g Y₁ : M.Domain}
    {μ : Td_mark_context_m M}
    (sec : Td_seed_section_d Z μ.Y J s l Y P₁ K γ R)
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (dsc : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P)
    (closed₀ : Ec_closed_d τ W) (γW : M.mem γ W)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (fh : M.IsSetFunction I h)
    (fs : M.IsSetFunctionFromTo I s l μ.Y) (sh : M.MemberSubset s h) (lw : M.mem l ω)
    (last : Ic_at_d H j X₁ A₁ π₁ z₁ W₁ α₁) (hg : It_map_d G' o j g) (YY₁ : Rd_entry_d Y Y₁ g)
    (aW : M.mem a W₁) (seq : Td_seed_sequence_d μ.Y J h G' j l Y₁ a)
    (p₁ : M.IsPowerSetOf P₁ P) (pW : M.mem P₁ W) (kW : M.mem K W) (rW : M.mem R W) :
    ∃ R', Rd_entry_d R R' g ∧ M.mem a R' := by
  let kp := ZF.modelsKP Z
  let d := hist.diagram
  have hw := tree.omega
  have nw {n} (hn : M.mem n l) := hw.transitive kp l lw n hn
  have ol := (hw.isOrdinal kp).mem lw
  have push {s t n u : M.Domain} (st : M.MemberSubset s t) (nu : Rd_entry_d n u s) : Rd_entry_d n u t :=
    nu.elim fun v h => ⟨v,h.1,st v h.2⟩
  have front {n k r : M.Domain} (hn : M.mem n l) (ns : M.SuccessorOf k n) (fr : Fn0_d k μ.Y r)
      (rh : M.MemberSubset r h) : M.MemberSubset r s := by
    have kl : M.MemberSubset k l := fun x hx => ((ns x).mp hx).elim
      (fun xn => ol.transitive n hn x xn) (fun eq => (Z.1.eq_of_same_members x n eq).symm ▸ hn)
    have rf := fn0_function_l kp fr
    exact ds_prefix_mono_l I rf fs.1 ((ds_restrict_iff_l I rf fh).mpr rh)
      ((ds_restrict_iff_l I fs fh).mpr sh) kl
  obtain_dep ⟨_,_,oz,rr⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,S₀,_,_,_,_,_,mW,_,model,_,_,_,_⟩ := rr
  obtain_dep ⟨_,_,jz,rr₁⟩ := hist.row_l Z last
  obtain_dep ⟨_,_,S₁,_,_,_,_,_,m₁,_,model₁,_,_,_,_⟩ := rr₁
  have tr₁ := model₁.source.transitive
  have map := d.elementary o j g z W S₀ z₁ W₁ S₁ hg oz jz mW.1 m₁.1
  obtain_dep ⟨β,_,γβ⟩ := map.1.1.2.2 γ γW
  obtain_dep ⟨P',_,PP'⟩ := map.1.1.2.2 P₁ pW
  obtain_dep ⟨R',_,RR'⟩ := map.1.1.2.2 R rW
  obtain_dep ⟨r,ri⟩ := card.2.symm Z I
  have size : M.CardinalLessOrEqual I P τ := ⟨r,ri.1⟩
  obtain_dep ⟨KK,fc⟩ := sec.domains_fixed_l Z model.source closed₀ mW m₁ tr₁ map lw kW PP' p₁ power size
  have ll := map.natural_l Z hw model.source.transitive tr₁ mW m₁ model.source.omega_mem l lw
  refine ⟨R',RR',(sec.image_l Z hw model.source.transitive tr₁ mW m₁ map ll YY₁ PP' KK γβ RR' a aW).mpr ?_⟩
  have norm {n y : M.Domain} (hn : M.mem n l) (ny : Rd_entry_d n y a) :
      ∃ A₀, Rd_entry_d n A₀ K ∧ Fn0_d A₀ β y := by
    have coord := ((seq.coordinate n y).mp ny).2
    obtain_dep ⟨k,r,w,A₀,b,u,p₀,i,g₀,X₀,A₂,π₀,z₀,V₀,α₀,j₀,β₀,ns,fr,rh,rw,pair,fiber,nu,ui,ig,by₀,
      here,iz,hj₀,γβ₀,b₀V,a₀V,f₀V,fn⟩ :=
      coord.capture_l Z CM (nw hn) seeds letters bad p work empty code power card closed₀ γW bound tree hist root cut
    have nA := (sec.domain n A₀).mpr ⟨hn,k,r,w,b,ns,fr,front hn ns fr rh,rw,pair⟩
    obtain_dep ⟨_,_,_,r₀⟩ := hist.row_l Z here
    obtain_dep ⟨_,_,R₀,_,_,_,_,_,m₀,_,model₀,_,_,_,_⟩ := r₀
    have tr := model₀.source.transitive
    have step := d.elementary i j g₀ z₀ V₀ R₀ z₁ W₁ S₁ ig iz jz m₀.1 m₁.1
    have iw := (d.model_domain i).mpr ⟨z₀,iz⟩
    have closed := (hist.continuum_l Z CM tree empty root closed₀ power card i X₀ A₂ π₀ z₀ V₀ α₀ iw here).1
    have keys x (hx : M.mem x A₀) : M.MemberSubset x ω := by
      obtain_dep ⟨h,_,_,he⟩ := (fiber.1 x).mp hx
      exact (power x).mp (code.1.output_mem_of_pairMember he)
    have AA := ec_real_family_fixed_l Z model₀.source closed m₀ m₁ tr₁ step power size a₀V keys
    obtain_dep ⟨β₁,_,β₀β₁⟩ := step.1.1.2.2 β₀ b₀V
    have eβ := map.1.1.1.2 γ β₁ β (d.comp o i j j₀ g₀ g hj₀ ig hg γ β₀ β₁ γβ₀ β₀β₁) γβ
    exact ⟨A₀,nA,(step.function_l Z hw tr tr₁ m₀ m₁ AA (eβ ▸ β₀β₁) by₀).mp fn⟩
  refine ⟨seq.function,?_,?_⟩
  · intro n hn A₀ _ y _ nA ny
    obtain_dep ⟨A₂,nB,fn⟩ := norm hn ny
    exact fc.1.2 n A₂ A₀ nB nA ▸ fn
  intro n hn m hm nm A₀ _ x _ y _ mA nx my r hr ξ _ rξ
  have co₀ := ((seq.coordinate n x).mp nx).2
  have co₁ := ((seq.coordinate m y).mp my).2
  obtain_dep ⟨k₀,s₀,w₀,D₀,f₀,u,p₀,i,g₀,X₀,A₂,π₀,z₀,V₀,α₀,j₀,β₀,ns,fr,s₀h,s₀w,wp,F₀,nu,ui,ig,fx,
    here,iz,_,_,b₀V,d₀V,f₀V,fn₀⟩ :=
    co₀.capture_l Z CM (nw hn) seeds letters bad p work empty code power card closed₀ γW bound tree hist root cut
  obtain_dep ⟨k₁,s₁,w₁,D₁,f₁,v,p₁',k,g₁,X₂,A₃,π₂,z₂,V₂,α₂,j₁,β₂,ms,ft,s₁h,s₁w,wq,F₁,mv,vk,kg,fy,
    there,kz,_,_,b₂V,d₁V,f₁V,fn₁⟩ :=
    co₁.capture_l Z CM (nw hm) seeds letters bad p work empty code power card closed₀ γW bound tree hist root cut
  have s₁s := front hm ms ft s₁h
  have mD := (sec.domain m D₁).mpr ⟨hm,k₁,s₁,w₁,f₁,ms,ft,s₁s,s₁w,wq⟩
  have eD := fc.1.2 m A₀ D₁ mA mD
  have rD := eD ▸ hr
  have nk : M.mem n k₁ := (ms n).mpr (.inl nm)
  have sub : M.MemberSubset s₀ s₁ := by
    have ksub : M.MemberSubset k₀ k₁ := fun q hq => ((ns q).mp hq).elim
      (fun qn => ((hw.isOrdinal kp).mem (hw.1.2 m (nw hm) |>.elim fun u h =>
        (h.1.eq Z.1 ms) ▸ h.2)).transitive n nk q qn)
      (fun eq => (Z.1.eq_of_same_members q n eq).symm ▸ nk)
    let fs₀ := fn0_function_l kp fr
    let fs₁ := fn0_function_l kp ft
    exact ds_prefix_mono_l I fs₀ fs₁.1
      ((ds_restrict_iff_l I fs₀ fh).mpr s₀h) ((ds_restrict_iff_l I fs₁ fh).mpr s₁h) ksub
  have iw := (d.model_domain i).mpr ⟨z₀,iz⟩
  obtain_dep ⟨lt,ik⟩ := cut.edges n m u v p₀ p₁' i k nm (push s₀h nu) (push s₁h mv) ui vk
  obtain ⟨g₂,ikg⟩ := d.map_l Z ik
  obtain_dep ⟨_,_,_,row₀⟩ := hist.row_l Z here
  obtain_dep ⟨_,_,R₀,_,_,_,_,_,m₀,_,model₀,_,_,_,_⟩ := row₀
  obtain_dep ⟨_,_,_,row₂⟩ := hist.row_l Z there
  obtain_dep ⟨_,_,R₂,_,_,_,_,_,m₂,_,model₂,_,_,_,_⟩ := row₂
  have tr₂ := model₂.source.transitive
  have step := d.elementary i k g₂ z₀ V₀ R₀ z₂ V₂ R₂ ikg iz kz m₀.1 m₂.1
  have closed := (hist.continuum_l Z CM tree empty root closed₀ power card i X₀ A₂ π₀ z₀ V₀ α₀ iw here).1
  obtain_dep ⟨_,_,b,β',bV,bβ,fb,_,fn,drop⟩ := F₀.transport_l Z CM dsc bad p work empty code cut F₁
    sub s₁h nu mv ui vk lt ikg m₀ m₂ tr₂ step model₀.source closed power size f₀V b₀V fn₀
  have step₁ := d.elementary k j g₁ z₂ V₂ R₂ z₁ W₁ S₁ kg kz jz m₂.1 m₁.1
  obtain_dep ⟨x',_,bx⟩ := step₁.1.1.2.2 b bV
  have endMap := d.elementary i j g₀ z₀ V₀ R₀ z₁ W₁ S₁ ig iz jz m₀.1 m₁.1
  have xe := endMap.1.1.1.2 f₀ x' x (d.comp i k j g₂ g₁ g₀ ikg kg ig f₀ b x' fb bx) fx
  have bx' := xe ▸ bx
  obtain_dep ⟨ξ₀,ξ₀β₂,rξ₀⟩ := fn₁.2.1 r rD
  obtain_dep ⟨η,rη,lt⟩ := drop r ξ₀ rξ₀
  obtain_dep ⟨h,_,_,he⟩ := (F₁.1 r).mp rD
  have rr := ec_subset_omega_fixed_l Z hw tr₂ tr₁ m₂ m₁ step₁ model₂.source.omega_mem
    (tr₂ D₁ d₁V r rD) ((power r).mp (code.1.output_mem_of_pairMember he))
  obtain_dep ⟨ξ',_,ii⟩ := step₁.1.1.2.2 ξ₀ (tr₂ β₂ b₂V ξ₀ ξ₀β₂)
  obtain_dep ⟨η',_,jj⟩ := step₁.1.1.2.2 η (tr₂ β' bβ η (fn.bound_l rη).2)
  have ry := (step₁.entry_l Z hw tr₂ tr₁ m₂ m₁ rr ii fy).mp rξ₀
  obtain_dep ⟨_,mD',fn'⟩ := norm hm my
  have de := fc.1.2 m _ D₁ mD' mD
  have ye := (fn0_function_l kp (de ▸ fn')).1.2 r ξ' ξ ry rξ
  have rx := (step₁.entry_l Z hw tr₂ tr₁ m₂ m₁ rr jj bx').mp rη
  obtain_dep ⟨_,nD,fn'⟩ := norm hn nx
  exact ⟨η',(fn'.bound_l rx).2,rx,ye ▸ (Smap_d.member_l I Z hw m₂ m₁ step₁ ii jj).mp lt⟩

end YesMetaZFC.SetTheory.LargeCardinal
