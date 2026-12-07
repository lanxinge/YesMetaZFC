import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedSeeds
import YesMetaZFC.SetTheory.Card.Cantor

/-! # 同一有限词的全部纤维种子进入同一个末标记模型 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 第 n 个坐标是长度 n＋1 的原词对应的纤维函数沿真实边的像。 -/
set_predicate Td_seed_coordinate_d / td_seed_coordinate_m (Y J h G j n y) in M using Z.1 :=
  ⟪∃ l s w B f u p i g, KP.succ0_sat_l(l,n) ∧ Fn0_d(l,Y,s) ∧ s ⊆ h ∧
    rd_entry0_sat_l(s,w,J) ∧ kpair0_sat_l(w,B,f) ∧ rd_entry0_sat_l(n,u,s) ∧ kpair0_sat_l(u,p,i) ∧
    it_map_sat_l(G,i,j,g) ∧ rd_entry0_sat_l(f,y,g)⟫

structure Td_seed_sequence_d (Y J h G j l U a : M.Domain) : Prop where
  function : Fn0_d l U a
  coordinate : ∀ n y, Rd_entry_d n y a ↔ M.mem n l ∧ Td_seed_coordinate_d Y J h G j n y

private theorem td_seed_arrow_function_l {ω T Q G i j g : M.Domain}
    (d : It_diagram_d I ω ω T Q G) (ig : It_map_d G i j g) : M.IsSetFunction I g := by
  obtain_dep ⟨iw,jw⟩ := d.order.bound i j (d.map_bound_l Z ig)
  obtain_dep ⟨c,X,R,ic,mx⟩ := d.model_l Z iw
  obtain_dep ⟨e,Y,S,je,my⟩ := d.model_l Z jw
  exact (d.elementary i j g c X R e Y S ig ic je mx my).1.1.1

theorem Td_seed_coordinate_d.unique_l {ω Y D A J h T Q G j n x y : M.Domain}
    (fh : M.IsSetFunction I h)
    (table : M.IsSetFunctionFromTo I J D A) (diag : It_diagram_d I ω ω T Q G)
    (x₀ : Td_seed_coordinate_d Y J h G j n x) (y₀ : Td_seed_coordinate_d Y J h G j n y) : x = y := by
  obtain_dep ⟨l,s,w,B,f,u,p,i,g,ns,fs,sh,sw,wf,nu,ui,ig,fx⟩ := x₀
  obtain_dep ⟨l',s',w',B',f',u',p',i',g',ns',fs',sh',sw',wf',nu',ui',ig',fy⟩ := y₀
  obtain rfl := ns.eq Z.1 ns'
  let kp := ZF.modelsKP Z
  have sr := (ds_restrict_iff_l I (fn0_function_l kp fs) fh).mpr sh
  have sr' := (ds_restrict_iff_l I (fn0_function_l kp fs') fh).mpr sh'
  obtain rfl := sr.eq Z.1 sr'
  obtain rfl := table.1.2 s w w' sw sw'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M wf wf'
  obtain rfl := (fn0_function_l kp fs).1.2 n u u' nu nu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
  obtain rfl := diag.map_unique_l Z ig ig'
  exact (td_seed_arrow_function_l Z diag ig).2 f x y fx fy

/-- 相容有限标记的严格先后在实际阶段编号上也严格。 -/
theorem Td_mark_work_d.seed_edge_l {ω L h H Q' G' T Q G E n m u v a b i j : M.Domain}
    (cut : Td_mark_work_d L h H Q' G' T Q G E) (order : It_order_d ω T)
    (fh : M.IsSetFunction I h) (nu : Rd_entry_d n u h) (mv : Rd_entry_d m v h)
    (ui : KPair_d M u a i) (vj : KPair_d M v b j) (jw : M.mem j ω)
    (nm : n = m ∨ M.mem n m) : Rd_entry_d i j T := by
  rcases nm with rfl | lt
  · have uv := fh.2 n u v nu mv
    have ij := (kpair_injective_l M (uv ▸ ui) vj).2
    subst i
    exact order.refl j jw
  · exact (cut.edges n m u v a b i j lt nu mv ui vj).2

/-- 用同一个集合递归读取全部内部有限坐标，并由末标记模型的连续统闭性收进整列。 -/
theorem Td_seed_table_d.sequence_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D F θ e P τ γ S A₀ J Y Y₀ s w h
      T Q G E Λ H Q' G' : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P)
    (closed₀ : Ec_closed_d τ W) (γW : M.mem γ W)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (fh : M.IsSetFunction I h)
    (sh : M.MemberSubset s h) (sw : Rd_entry_d s w J) :
    ∃ m l v q j X₁ A₁ π₁ z₁ W₁ α₁ g U a,
      M.SuccessorOf l m ∧ Fn0_d l μ.Y s ∧ Rd_entry_d m v s ∧ KPair_d M v q j ∧
      Ic_at_d H j X₁ A₁ π₁ z₁ W₁ α₁ ∧ Rd_entry_d j z₁ Q' ∧
      It_map_d G' o j g ∧ Rd_entry_d Y U g ∧ M.mem a W₁ ∧
      Td_seed_sequence_d μ.Y J h G' j l U a := by
  let kp := ZF.modelsKP Z
  let d := hist.diagram
  have hw := tree.omega
  have marks : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T := p.time ▸ p.tree
  have push {w v n u : M.Domain} (wv : M.MemberSubset w v) (nu : Rd_entry_d n u w) : Rd_entry_d n u v :=
    nu.elim fun b b' => ⟨b,b'.1,wv b b'.2⟩
  obtain_dep ⟨m,l,B₁,φ,v,q,j,X₁,A₁,π₁,z₁,W₁,α₁,g,β,ms,fs,_,_,mv,vj,first,jz,hg,_,_,_,_,_,_,U,YU,_⟩ :=
    seeds.capture_l Z CM letters bad p work empty code power card closed₀ γW bound tree hist root cut sh sw
  obtain_dep ⟨_,_,_,row₁⟩ := hist.row_l Z first
  obtain_dep ⟨_,_,R₁,_,_,_,_,_,m₁,_,model₁,_,_,_,_⟩ := row₁
  obtain_dep ⟨_,_,oz,row⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,_,_,_,_,_⟩ := row
  have tr := model₁.source.transitive
  have vm := push sh mv
  obtain_dep ⟨q',_,j',jw',vj'⟩ := (marks.alphabet v).mp ((fn0_function_l kp fs).output_mem_of_pairMember mv)
  have jw := (kpair_injective_l M vj' vj).2 ▸ jw'
  have sT := ((seeds.domain s).mp (seeds.function.input_mem_of_pairMember sw)).1
  have sf := fn0_function_l kp fs
  obtain_dep ⟨l',l'w,len⟩ := (marks.words s).mp (marks.tree.1 s sT)
  have lw : M.mem l ω := ((fn0_function_l kp fs).2.1.eq Z.1 len.2.1).symm ▸ l'w
  have nw {n : M.Domain} (hn : M.mem n l) := hw.transitive kp l lw n hn
  let ρ : Env M 5 := ⟨fun k => [j,G',h,J,μ.Y].get k,fun _ => j⟩
  let χ : BinarySchema 5 := { code := closedₛ (td_seed_coordinate_m (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat n y : χ.denote ρ n y ↔ Td_seed_coordinate_d μ.Y J h G' j n y := readₛ td_seed_coordinate_sat_l Z ..
  have into n y (hn : M.mem n l) (ny : χ.denote ρ n y) : M.mem y U := by
    obtain_dep ⟨k,r,w₀,D₀,f₀,u,a,i,g₀,ns,fr,rh,rw,cw,nu,ui,ig₀,fy⟩ := (sat n y).mp ny
    obtain_dep ⟨n₀,k₀,D₁,f₁,u₀,a₀,i₀,X₀,A₀,π₀,z₀,W₀,α₀,b,β₀,ns₀,fr₀,cw₀,_,nu₀,ui₀,here,iz,
      hb,_,_,_,_,fW,_,U₀,YU₀,fU₀⟩ :=
      seeds.capture_l Z CM letters bad p work empty code power card closed₀ γW bound tree hist root cut rh rw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cw cw₀
    have kk := (fn0_function_l kp fr).2.1.eq Z.1 (fn0_function_l kp fr₀).2.1
    have nn := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal kp).mem (nw hn)) ns (kk.symm ▸ ns₀)
    have uu := (fn0_function_l kp fr).1.2 n u u₀ nu (nn.symm ▸ nu₀)
    have ii := (kpair_injective_l M (uu ▸ ui) ui₀).2
    obtain_dep ⟨_,_,_,row₀⟩ := hist.row_l Z here
    obtain_dep ⟨_,_,R₀,_,_,_,_,_,m₀,_,_,_,_,_,_⟩ := row₀
    have m := d.elementary i j g₀ z₀ W₀ R₀ z₁ W₁ R₁ ig₀ (ii.symm ▸ iz) jz m₀.1 m₁.1
    have b' : It_map_d G' o i b := ii.symm ▸ hb
    have m₀b := d.elementary o i b z W R z₀ W₀ R₀ b' oz (ii.symm ▸ iz) mW.1 m₀.1
    obtain_dep ⟨U',_,U₀U'⟩ := m.1.1.2.2 U₀ (m₀b.1.1.output_mem_of_pairMember YU₀)
    have e := d.comp o i j b g₀ g b' ig₀ hg Y U₀ U' YU₀ U₀U'
    have m₁g := d.elementary o j g z W R z₁ W₁ R₁ hg oz jz mW.1 m₁.1
    have uu' := m₁g.1.1.1.2 Y U' U e YU
    exact uu' ▸ (Smap_d.member_l I Z hw m₀ m₁ m fy U₀U').mp fU₀
  obtain_dep ⟨a,fa,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I χ ρ (source := l) (target := U)
    (fun n hn => by
      obtain_dep ⟨k,ns,kw⟩ := hw.1.2 n (nw hn)
      have kl : M.MemberSubset k l := fun x hx => ((ns x).mp hx).elim
        (fun xn => ((hw.isOrdinal kp).mem lw).transitive n hn x xn)
        (fun e => (Z.1.eq_of_same_members x n e).symm ▸ hn)
      obtain_dep ⟨r,rh⟩ := ZF.exists_restriction Z I s k
      have fr := rh.isSetFunctionFromTo sf kl
      have rs := (ds_restrict_iff_l I fr sf.1).mp rh
      have rT := marks.tree.2 s sT r ((marks.words r).mpr ⟨k,kw,fr⟩) rs
      have rh' : M.MemberSubset r h := fun x hx => sh x (rs x hx)
      have rS := (seeds.domain r).mpr ⟨rT,n,k,ns,fn0_of_function_l kp fr⟩
      obtain_dep ⟨w₀,_,rw⟩ := seeds.function.2.2 r rS
      obtain_dep ⟨n₀,k₀,D₀,f₀,u,b,i,X₀,A₀,π₀,z₀,W₀,α₀,g₀,β₀,ns₀,fr₀,wf,_,nu₀,ui,node,iz,
        _,_,_,_,_,fW,_⟩ :=
        seeds.capture_l Z CM letters bad p work empty code power card closed₀ γW bound tree hist root cut
          rh' rw
      have kk := fr.2.1.eq Z.1 (fn0_function_l kp fr₀).2.1
      have nn := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal kp).mem (nw hn)) ns (kk.symm ▸ ns₀)
      have nu : Rd_entry_d n u r := nn.symm ▸ nu₀
      have uh := push rh' nu
      have nm := ((ms n).mp hn).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members n m eq))
      have ij := cut.seed_edge_l Z d.order fh uh vm ui vj jw nm
      obtain_dep ⟨a',ha'⟩ := d.map_l Z ij
      obtain_dep ⟨_,_,_,row₀⟩ := hist.row_l Z node
      obtain_dep ⟨_,_,R₀,_,_,_,_,_,m₀,_,_,_,_,_,_⟩ := row₀
      have map := d.elementary i j a' z₀ W₀ R₀ z₁ W₁ R₁ ha' iz jz m₀.1 m₁.1
      obtain_dep ⟨y,_,fy⟩ := map.1.1.2.2 f₀ fW
      exact ⟨y,(sat n y).mpr ⟨k,r,w₀,D₀,f₀,u,b,i,a',ns,fn0_of_function_l kp fr,
        rh',rw,wf,nu,ui,ha',fy⟩⟩)
    (fun n _ x y hx hy => Td_seed_coordinate_d.unique_l Z fh seeds.function d
      ((sat n x).mp hx) ((sat n y).mp hy))
    (fun n y hn => into n y hn)
  obtain_dep ⟨b,bi⟩ := ZF.exists_inclusionInjection Z I (hw.transitive kp l lw)
  obtain_dep ⟨c',ci⟩ := ZF.exists_singletonInjectionToPowerSet Z I power
  obtain_dep ⟨r,ri⟩ := card.2.symm Z I
  obtain_dep ⟨h',hi⟩ := ZF.exists_compositionInjection Z I bi ci
  have size := ZF.exists_compositionInjection Z I hi ri.1
  have closed := (hist.continuum_l Z CM tree empty root closed₀ power card j X₁ A₁ π₁ z₁ W₁ α₁ jw first).1
  have fn := fn0_of_function_l kp fa
  have U' := (d.elementary o j g z W R z₁ W₁ R₁ hg oz jz mW.1 m₁.1).1.1.output_mem_of_pairMember YU
  have aW := closed.small_graph_l Z CM hw model₁.source.omega_mem tr m₁ model₁.source.theory
    (model₁.source.algebra_l kp).pair size fn
    (fun n hn => tr ω model₁.source.omega_mem n (nw hn))
    (fun n y ny => tr U U' y (fa.output_mem_of_pairMember ny))
  exact_pack ⟨m,l,v,q,j,X₁,A₁,π₁,z₁,W₁,α₁,g,U,a,ms,fs,mv,vj,first,jz,hg,YU,aW,fn,
    fun n y => (rows n y).trans (and_congr_right (fun _ => sat n y))⟩

/-- 读回坐标所用的原纤维函数及其工作结点。 -/
theorem Td_seed_coordinate_d.capture_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D F θ e P τ γ S A₀ J Y Y₀ h
      T Q G E Λ H Q' G' j n y : M.Domain} {μ : Td_mark_context_m M}
    (coord : Td_seed_coordinate_d μ.Y J h G' j n y) (nw : M.mem n ω)
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P)
    (closed₀ : Ec_closed_d τ W) (γW : M.mem γ W)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E) :
    ∃ k r w B f u a i g X₀ A₁ π₀ z₀ V₀ α₀ b β,
      M.SuccessorOf k n ∧ Fn0_d k μ.Y r ∧ M.MemberSubset r h ∧ Rd_entry_d r w J ∧ KPair_d M w B f ∧
      Td_seed_fiber_d D e F θ r n B f ∧ Rd_entry_d n u r ∧ KPair_d M u a i ∧
      It_map_d G' i j g ∧ Rd_entry_d f y g ∧ Ic_at_d H i X₀ A₁ π₀ z₀ V₀ α₀ ∧
      Rd_entry_d i z₀ Q' ∧ It_map_d G' o i b ∧ Rd_entry_d γ β b ∧
      M.mem β V₀ ∧ M.mem B V₀ ∧ M.mem f V₀ ∧ Fn0_d B β f := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨k,r,w,B,f,u,a,i,g,ns,fr,rh,rw,wf,nu,ui,ig,fy⟩ := coord
  obtain_dep ⟨n₀,k₀,B₀,f₀,u₀,a₀,i₀,X₀,A₁,π₀,z₀,V₀,α₀,b,β,ns₀,fr₀,wf₀,fiber,nu₀,ui₀,here,iz,
    hb,γβ,_,βV,bV,fV,fn,_⟩ :=
    seeds.capture_l Z CM letters bad p work empty code power card closed₀ γW bound tree hist root cut rh rw
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M wf wf₀
  have kk := (fn0_function_l kp fr).2.1.eq Z.1 (fn0_function_l kp fr₀).2.1
  have nn := Structure.SuccessorOf.predecessor_eq Z.1 ((tree.omega.isOrdinal kp).mem nw) ns (kk.symm ▸ ns₀)
  have uu := (fn0_function_l kp fr).1.2 n u u₀ nu (nn.symm ▸ nu₀)
  have ii := (kpair_injective_l M (uu ▸ ui) ui₀).2
  exact_pack ⟨k,r,w,B,f,u,a,i,g,X₀,A₁,π₀,z₀,V₀,α₀,b,β,ns,fr,rh,rw,wf,nn.symm ▸ fiber,nu,ui,ig,fy,
    ii.symm ▸ here,ii.symm ▸ iz,ii.symm ▸ hb,γβ,βV,bV,fV,fn⟩

/-- 比较共用表中两个相容有限词的种子，即使它们由不同的完整标记枝读取。
    前一列沿真实边的像恰是后一列的前缀。 -/
theorem Td_seed_sequence_d.prefix_l
    {ω Y J D A L h₀ h₁ s₀ s₁ l₀ l₁ m₀ m₁ u₀ u₁ a₀ a₁ i j U₀ U₁ v₀ v₁ c₀ c₁ W₀ W₁ R₀ R₁
      T₀ Q₀ G₀ E₀ H₀ Q₀' G₀' T₁ Q₁ G₁ E₁ H₁ Q₁' G₁' : M.Domain}
    (hw : M.IsOmega ω) (lf : M.IsSetFunction I L) (table : M.IsSetFunctionFromTo I J D A)
    (d₁ : It_diagram_d I ω ω T₁ Q₁' G₁')
    (cut₀ : Td_mark_work_d L h₀ H₀ Q₀' G₀' T₀ Q₀ G₀ E₀)
    (cut₁ : Td_mark_work_d L h₁ H₁ Q₁' G₁' T₁ Q₁ G₁ E₁)
    (fh₀ : M.IsSetFunction I h₀) (fh₁ : M.IsSetFunction I h₁)
    (fs₀ : Fn0_d l₀ Y s₀) (fs₁ : Fn0_d l₁ Y s₁)
    (sh₀ : M.MemberSubset s₀ h₀) (sh₁ : M.MemberSubset s₁ h₁) (sub : M.MemberSubset s₀ s₁)
    (ms₀ : M.SuccessorOf l₀ m₀) (ms₁ : M.SuccessorOf l₁ m₁)
    (mu₀ : Rd_entry_d m₀ u₀ s₀) (mu₁ : Rd_entry_d m₁ u₁ s₁)
    (ui : KPair_d M u₀ a₀ i) (uj : KPair_d M u₁ a₁ j)
    (ic : Rd_entry_d i c₀ Q₀') (jc : Rd_entry_d j c₁ Q₁')
    (src : Smem_d I c₀ W₀ R₀) (dst : Smem_d I c₁ W₁ R₁)
    (tr₀ : M.TransitiveSet W₀) (tr₁ : M.TransitiveSet W₁)
    (wW : M.mem ω W₀) (lω₀ : M.mem l₀ ω) (uW : M.mem U₀ W₀) (vW : M.mem v₀ W₀)
    (s₀' : Td_seed_sequence_d Y J h₀ G₀' i l₀ U₀ v₀)
    (s₁' : Td_seed_sequence_d Y J h₁ G₁' j l₁ U₁ v₁) :
    ∃ g v, It_map_d G₁' i j g ∧ Rd_entry_d v₀ v g ∧ M.IsRestrictionOf I v v₁ l₀ := by
  let kp := ZF.modelsKP Z
  have push {x y n u : M.Domain} (xy : M.MemberSubset x y) (nu : Rd_entry_d n u x) : Rd_entry_d n u y :=
    nu.elim fun r h => ⟨r,h.1,xy r h.2⟩
  have fs := fn0_function_l kp fs₀
  have ft := fn0_function_l kp fs₁
  have lω := hw.transitive kp l₀ lω₀
  have lsub : M.MemberSubset l₀ l₁ := fun n hn => by
    obtain_dep ⟨u,_,nu⟩ := fs.2.2 n hn
    exact ft.input_mem_of_pairMember (push sub nu)
  have ms := lsub m₀ ms₀.predecessor_mem
  have mm := ((ms₁ m₀).mp ms).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members m₀ m₁ eq))
  have later₀ := push sh₁ (push sub mu₀)
  have later₁ := push sh₁ mu₁
  have jw := (d₁.model_domain j).mpr ⟨c₁,jc⟩
  have ij := cut₁.seed_edge_l Z d₁.order fh₁ later₀ later₁ ui uj jw mm
  obtain_dep ⟨g,hg⟩ := d₁.map_l Z ij
  obtain_dep ⟨_,i',w,ui',iw',same,_⟩ := Td_mark_work_d.agree_l Z lf cut₀ cut₁ (push sh₀ mu₀) later₀
  have iv := (kpair_injective_l M ui' ui).2 ▸ iw'
  have ic' := (same.models i c₀ iv).mp ic
  have map := d₁.elementary i j g c₀ W₀ R₀ c₁ W₁ R₁ hg ic' jc src.1 dst.1
  have point {n x y : M.Domain} (nx : Rd_entry_d n x v₀) (ny : Rd_entry_d n y v₁) : Rd_entry_d x y g := by
    obtain_dep ⟨hn,k,r,t,C,f,u,p,k₀,g₀,su,fr,rh,rt,tf,nu,uk,hg₀,fx⟩ := (s₀'.coordinate n x).mp nx
    obtain_dep ⟨_,k',r',t',C',f',u',p',k₁,g₁,su',fr',rh',rt',tf',nu',uk',hg₁,fy⟩ :=
      (s₁'.coordinate n y).mp ny
    obtain rfl := su.eq Z.1 su'
    have fr₀ := fn0_function_l kp fr
    have fr₁ := fn0_function_l kp fr'
    have kr : M.MemberSubset k l₀ := fun a ha => ((su a).mp ha).elim
      (fun an => ((hw.isOrdinal kp).mem lω₀).transitive n hn a an)
      (fun eq => (Z.1.eq_of_same_members a n eq).symm ▸ hn)
    have rs := ds_prefix_mono_l I fr₀ fs.1
      ((ds_restrict_iff_l I fr₀ fh₀).mpr rh) ((ds_restrict_iff_l I fs fh₀).mpr sh₀) kr
    have rh₁ : M.MemberSubset r h₁ := fun a ha => sh₁ a (sub a (rs a ha))
    have eq := ((ds_restrict_iff_l I fr₀ fh₁).mpr rh₁).eq Z.1 ((ds_restrict_iff_l I fr₁ fh₁).mpr rh')
    subst r'
    obtain rfl := table.1.2 r t t' rt rt'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tf tf'
    obtain rfl := fr₀.1.2 n u u' nu nu'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uk uk'
    have fgy := d₁.comp k₀ i j g₀ g g₁ ((same.maps k₀ i g₀ iv).mp hg₀) hg hg₁
    have xW := tr₀ U₀ uW x (s₀'.function.bound_l nx).2
    obtain_dep ⟨z,_,xz⟩ := map.1.1.2.2 x xW
    have eq := (td_seed_arrow_function_l Z d₁ hg₁).2 f z y (fgy f x z fx xz) fy
    exact eq ▸ xz
  obtain_dep ⟨v,vV,vv⟩ := map.1.1.2.2 v₀ vW
  obtain_dep ⟨U',_,UU'⟩ := map.1.1.2.2 U₀ uW
  have nat := map.natural_l Z hw tr₀ tr₁ src dst wW
  have fn := fn0_function_l kp ((map.function_l Z hw tr₀ tr₁ src dst (nat l₀ lω₀) UU' vv).mp s₀'.function)
  refine ⟨g,v,hg,vv,(ds_restrict_iff_l I fn (fn0_function_l kp s₁'.function).1).mpr ?_⟩
  intro p hp
  obtain_dep ⟨n,z,pair⟩ := fn.1.1 p hp
  have nz : Rd_entry_d n z v := ⟨p,pair,hp⟩
  have hn := fn.input_mem_of_pairMember nz
  obtain_dep ⟨x,_,nx⟩ := s₀'.function.2.1 n hn
  obtain_dep ⟨y,_,ny⟩ := s₁'.function.2.1 n (lsub n hn)
  have new := (map.entry_l Z hw tr₀ tr₁ src dst (nat n (lω n hn)) (point nx ny) vv).mp nx
  have eq := fn.1.2 n z y nz new
  obtain_dep ⟨q,pair',hq⟩ := ny
  exact kpair_unique_l M Z.1 (eq ▸ pair) pair' ▸ hq

end YesMetaZFC.SetTheory.LargeCardinal
