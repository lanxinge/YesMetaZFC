import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredComponent
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Coordinates
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraSupport
import YesMetaZFC.Model.SetTheory.DirectedSystem.ElementaryFactor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.Model.SetTheory.ReducedPower.CopyConstant

/-! # 同一吸收边上的高层扩展器施加 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 源分量先限制到同一个相对子集代数，再经返回种子实际嵌入。 -/
private theorem ep_return_component_l {ω κ K L F c P R d Y S π a a' D D' U n G b p C T : M.Domain}
    (source : Ep_source_d I ω κ K P R) (mx : Smem_d I c P R)
    (yt : M.TransitiveSet Y) (my : Smem_d I d Y S) (map : Smap_d I ω c d P Y π)
    (family : Em_source_d ω κ L P F)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (hD : Ep_space_d κ n D) (au : Rd_entry_d a U F)
    (dd : Rd_entry_d D D' π) (seed : M.mem a' D')
    (decide : ∀ B B', M.mem B P → M.MemberSubset B D → Rd_entry_d B B' π →
      (M.mem B U ↔ M.mem a' B'))
    (functions : ∀ f, M.mem f G ↔ M.mem f P ∧ Fn0_d D P f)
    (mod : Rp_model_d I D P U R b G p C T) :
    ∃ f, Smap_d I ω b d C Y f ∧
      (∀ B y, Rd_entry_d B y f ↔ M.mem B C ∧ ∃ g, M.mem g B ∧ Ee_value_d π a' g y) ∧
      ∀ B y g, Rd_entry_d B y f → M.mem g B → Ee_value_d π a' g y := by
  have u := family.at_l Z.1 au ha hD
  have dP := source.space_mem_l Z hn hD
  obtain_dep ⟨Q,V,hQ,hV,memV,rel⟩ := rs_restrict_model_l Z source.omega source.transitive mx source.theory
    dP u functions mod
  have small : Sc_small_d P D :=
    (source.sequences.small_l Z source.omega source.transitive mx source.theory
      source.omega_mem source.cardinal_mem source.finite.mem_l (source.finite_l (ZF.modelsKP Z))
      (source.cardinal_small_l (ZF.modelsKP Z))).mono_l
      (fun s hs => ((source.finite_l (ZF.modelsKP Z)) s).mpr
        ⟨n,hn,fn0_function_l (ZF.modelsKP Z) ((hD s).mp hs)⟩)
  obtain_dep ⟨f,hf,value⟩ := ep_seed_component_l Z source.omega source.transitive yt mx my map
    source.theory source.collection ((rf_small_mem_l I (ZF.modelsKP Z) source.transitive mx dP).mpr small)
    dd seed hQ hV
    (fun B B' bQ bb => ((memV B).trans (and_iff_right bQ)).trans
      (decide B B' ((hQ B).mp bQ).1 ((hQ B).mp bQ).2 bb)) functions rel
  have eval g (hg : M.mem g G) : ∃ y, Ee_value_d π a' g y := by
    obtain_dep ⟨gP,gf⟩ := (functions g).mp hg
    obtain_dep ⟨_,W,wP,fn⟩ := source.function_l Z gP gf
    obtain_dep ⟨W',_,ww⟩ := map.1.1.2.2 W wP
    obtain_dep ⟨g',_,gg⟩ := map.1.1.2.2 g gP
    have moved := (map.function_l Z source.omega source.transitive yt mx my dd ww gg).mp fn
    obtain_dep ⟨y,_,ay⟩ := moved.2.1 a' seed
    exact ⟨y,g',gg,ay⟩
  have any B y g (by' : Rd_entry_d B y f) (hg : M.mem g B) : Ee_value_d π a' g y := by
    have gB := mod.map.member_l I Z.1 u.base (hf.1.1.input_mem_of_pairMember by') hg
    obtain_dep ⟨z,G',gg,az⟩ := eval g (mod.map.projection.input_mem_of_pairMember gB)
    have eq := hf.1.1.1.2 B z y (value g G' B z gg gB az) by'
    exact ⟨G',gg,eq ▸ az⟩
  refine ⟨f,hf,fun B y => ⟨?_,?_⟩,any⟩
  · intro by'
    have hB := hf.1.1.input_mem_of_pairMember by'
    obtain_dep ⟨g,gB⟩ := (mod.map.range B).mp hB
    have hg := mod.map.representative_l I u.base gB
    exact ⟨hB,g,hg,any B y g by' hg⟩
  · rintro ⟨hB,g,hg,G',gg,ay⟩
    exact value g G' B y gg (mod.map.member_l I Z.1 u.base hB hg) ay


/-- 高层代表的逐支撑求值关系，分离时使用实际的低层返回图。 -/
set_predicate Ep_return_node_d / ep_return_node_m (π η u y) in M :=
  ⟪∃ a b C f, jf_pair(u,a,C) ∧ f ∈ C ∧ jf_entry(a,b,η) ∧ ee_value_sat_l(π,b,f,y)⟫

private theorem ep_return_node_pair_l {π η u a C y : M.Domain} (hu : KPair_d M u a C) :
    Ep_return_node_d π η u y ↔ ∃ b f, M.mem f C ∧ Rd_entry_d a b η ∧ Ee_value_d π b f y := by
  refine ⟨?_,fun ⟨b,f,hf,ab,v⟩ => ⟨a,b,C,f,hu,hf,ab,v⟩⟩
  rintro ⟨a',b,C',f,p,hf,ab,v⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hu p
  exact ⟨b,f,hf,ab,v⟩


/-- 代表的重编号在同一个高层返回目标中逐点交换。 -/
private theorem ep_return_pull_l {ω κ κ' K P R c Y S d π m n r r' D E D' E' a b f g x y : M.Domain}
    (source : Ep_source_d I ω κ K P R) (mp : Smem_d I c P R)
    (yt : M.TransitiveSet Y) (my : Smem_d I d Y S) (map : Smap_d I ω c d P Y π)
    (hm : M.mem m ω) (hn : M.mem n ω) (hr : Fn0_d m n r)
    (kk : Rd_entry_d κ κ' π) (rr : Rd_entry_d r r' π)
    (hD : Ep_space_d κ m D) (hE : Ep_space_d κ n E)
    (dd : Rd_entry_d D D' π) (ee : Rd_entry_d E E' π)
    (ha : M.mem a D') (hb : M.mem b E') (cp : Cp0_d m n κ' r' b a)
    (hf : M.mem f P) (pull : Ep_pull_d κ P m n r f g)
    (ex : Ee_value_d π a f x) (ey : Ee_value_d π b g y) : x = y := by
  have hw := source.omega
  have kp := ZF.modelsKP Z
  have pt := source.transitive
  have nat := map.natural_l Z hw pt yt mp my source.omega_mem
  obtain_dep ⟨D₀,ds,ff⟩ := pull.1
  obtain_dep ⟨E₀,es,gg⟩ := pull.2.1
  have eD := Z.1.eq_of_same_members D₀ D (fun x => (ds x).trans (hD x).symm)
  have eE := Z.1.eq_of_same_members E₀ E (fun x => (es x).trans (hE x).symm)
  subst D₀ E₀
  obtain_dep ⟨t,ht,ft,ts⟩ := source.projection_l Z hm hn hr hD hE
  obtain_dep ⟨t',_,tt⟩ := map.1.1.2.2 t ht
  let φ : Formula 1 7 := Formula.forallMem (.bound 2) (Formula.forallMem (.bound 2)
    (.iff (rd_entry0_m (.bound 1) .newest (.bound 2))
      (cp0_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 1) .newest)))
  let ρ : Env M 7 := ⟨fun i => [t,D,E,r,κ,n,m].get i,fun _ => m⟩
  let τ : Env M 7 := ⟨fun i => [t',D',E',r',κ',n,m].get i,fun _ => m⟩
  have tr := smap_delta_l I Z hw pt yt mp my map φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (cp0_delta_l ..)))) ρ τ
    (Fin.cases tt (Fin.cases dd (Fin.cases ee (Fin.cases rr (Fin.cases kk
      (Fin.cases (nat n hn) (Fin.cases (nat m hm) (fun i => i.elim0))))))))
  have read (σ : Env M 7) : Formula.satisfies σ φ ↔ ∀ s, M.mem s (σ.bound 2) →
      ∀ u, M.mem u (σ.bound 1) → (Rd_entry_d s u (σ.bound 0) ↔
        Cp0_d (σ.bound 6) (σ.bound 5) (σ.bound 4) (σ.bound 3) s u) := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1,
      cp0_sat_l Z.1]
    rfl
  have bt := (read τ).mp (tr.mp ((read ρ).mpr (fun s hs u _ =>
    (ts s u).trans (and_iff_right hs)))) b hb a ha |>.mpr cp
  obtain_dep ⟨_,B,hB,fB⟩ := source.function_l Z hf ff
  obtain_dep ⟨B',_,bb⟩ := map.1.1.2.2 B hB
  have comp : Cp0_d E D B t f g := by
    have c₀ : Cp0_d E D P t f g := ⟨gg,fun s hs => by
      obtain_dep ⟨u,hu,su⟩ := ft.2.1 s hs
      obtain_dep ⟨v,hv,uv⟩ := ff.2.1 u hu
      exact ⟨u,hu,v,hv,su,uv,(pull.2.2 s u ((hE s).mp hs) ((ts s u).mp su).2 v).mpr uv⟩⟩
    exact c₀.retarget_l fB
  obtain_dep ⟨F,hf',ef⟩ := ex
  obtain_dep ⟨G,hg',eg⟩ := ey
  have ft' := (map.function_l Z hw pt yt mp my ee dd tt).mp ft
  have fB' := (map.function_l Z hw pt yt mp my dd bb hf').mp fB
  have comp' := (map.composition_l Z hw pt yt mp my ee dd bb tt hf' hg').mp comp
  exact (fn0_function_l kp comp'.1).1.2 b x y ((comp'.value_l ft' fB' bt).mpr ef) eg


/-- 旧高层函数取值于低层返回图给出的有限种子。 -/
set_predicate Nm_seed_image_d / nm_seed_image_m (ω κ L P σ η y) in M :=
  ⟪∃ a a' n D f, n ∈ ω ∧ esp_fn(n,L,a) ∧
    (∀ i j x, esp_entry(i,x,a) → esp_entry(j,x,a) → esp_eq(i,j)) ∧ Ep_space_d(κ,n,D) ∧
    f ∈ P ∧ esp_fn(D,P,f) ∧ esp_entry(a,a',η) ∧ Ee_value_d(σ,a',f,y)⟫

/-- 从一条已有低层返回的活动边构造高层超幂及其返回。两个图使用
同一有限支撑，整个高层商的良基性由到同一传递目标的图回拉。 -/
theorem It_ultra_d.high_return_l
    {ω κ K L X R F c d j N S k P R₀ c₀ π η σ e Y W V W₀ v K₀ : M.Domain}
    (low : It_ultra_d I ω κ L F c d j) (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d I ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L)
    (high : Ep_source_d I ω κ K₀ P R₀) (mp : Smem_d I c₀ P R₀)
    (xP : M.mem X P) (rank : Vr_d P k X) (hk : M.IsLimitOrdinal k)
    (my : Smem_d I e Y W) (yt : M.TransitiveSet Y) (map : Smap_d I ω c₀ e P Y σ)
    (mv : Smem_d I v V W₀) (vt : M.TransitiveSet V) (ret : Smap_d I ω d v N V η)
    (comp : It_comp_d j η π) (cut : M.IsRestrictionOf I π σ X) :
    ∃ l U S₀ i τ, Smem_d I l U S₀ ∧ M.TransitiveSet U ∧
      It_ultra_d I ω κ L F c₀ l i ∧ Smap_d I ω l e U Y τ ∧ It_comp_d i τ σ ∧
      (∀ a a', Ei_d ω L a → Rd_entry_d a a' η → Rd_entry_d a a' τ) ∧
      ∀ y, (∃ x, Rd_entry_d x y τ) ↔ Nm_seed_image_d ω κ L P σ η y := by
  have hw := source.omega
  have kp := ZF.modelsKP Z
  have xt := source.transitive
  have pt := high.transitive
  have nt := low.transitive_l Z mn.1
  have hj := low.elementary_l Z mx.1 mn.1
  have agree : Ea_agree_d ω κ X P := fun n D A hn hd sub =>
    high.rank_agree_l Z xP rank hk source.cardinal_mem n D A hn hd sub
  have fam := family.transfer_l agree
  have coh := coherent.transfer_l Z agree
  obtain_dep ⟨J,O,Z₀,A,p,T,B,q,c₁,C,R₁,system,limit,mdl,elem⟩ := ep_ultrapower_l Z high fam coh
  obtain ⟨Z₁,codes⟩ := system.codes
  have models := system.components
  have seeds {n a D U} (hn : M.mem n ω) (ha : Fn0_d n L a) (hD : Ep_space_d κ n D)
      (au : Rd_entry_d a U F) :=
    low.seed_return_l hZFC source mx mn family coherent atoms normal hκ hL pt xP rank mv map ret comp cut hn ha hD au
  have get {n a D} (hn : M.mem n ω) (ha : Fn0_d n L a) (hD : Ep_space_d κ n D) :
      ∃ D' a', Rd_entry_d D D' σ ∧ Rd_entry_d a a' η ∧ M.mem a' D' := by
    obtain_dep ⟨U,au⟩ := family.total n a hn ha
    obtain_dep ⟨D',a',dd,aa,h,_⟩ := seeds hn ha hD au
    exact ⟨D',a',dd,aa,h⟩
  have into a o (ao : Rd_entry_d a o Z₀) : ∃ D R g, Smdl_d I o D R ∧ Smap_d I ω o e D Y g ∧
      (∀ u B y, KPair_d M u a B → (Rd_entry_d B y g ↔ M.mem B D ∧ Ep_return_node_d σ η u y)) ∧
      ∀ B y f, Rd_entry_d B y g → M.mem f B → ∃ a', Rd_entry_d a a' η ∧ Ee_value_d σ a' f y := by
    obtain_dep ⟨n,D,U,G,p,C,T,hn,ha,hD,au,funs,raw⟩ := models a o ao
    obtain_dep ⟨D',a',dd,aa,h,decide⟩ := seeds hn ha hD au
    obtain_dep ⟨g,hg,gs,any⟩ := ep_return_component_l hZFC high mp yt my map fam hn ha hD au dd h decide funs raw
    refine_pack ⟨C,T,g,raw.code,hg,fun u B y up => (gs B y).trans (and_congr_right fun _ => ?_),
      fun B y f by' hf => ⟨a',aa,any B y f by' hf⟩⟩
    apply Iff.trans _ (ep_return_node_pair_l up).symm
    exact ⟨fun ⟨f,hf,v⟩ => ⟨a',f,hf,aa,v⟩,fun ⟨a'',f,hf,a₀,v⟩ =>
      ⟨f,hf,ret.1.1.1.2 a a'' a' a₀ aa ▸ v⟩⟩
  have atNode u (hu : M.mem u A) : ∃ a B o D f, KPair_d M u a B ∧ M.mem B D ∧ Smap_d I ω o e D Y f ∧
      ∀ y, Rd_entry_d B y f ↔ Ep_return_node_d σ η u y := by
    obtain_dep ⟨a,B,up,hat⟩ := (system.nodes u).mp hu
    obtain_dep ⟨o,D,R,ao,_,mm,hB⟩ := ep_at_model_l Z models hat
    obtain_dep ⟨D₀,R',f,mc,ef,fs,_⟩ := into a o ao
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mc mm
    exact_pack ⟨a,B,o,D₀,f,up,hB,ef,fun y => (fs u B y up).trans (and_iff_right hB)⟩
  let ρ : Env M 2 := ⟨Fin.cases η (fun _ => σ),fun _ => σ⟩
  let φ : BinarySchema 2 := {code := closedₛ ep_return_node_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat u y : φ.denote ρ u y ↔ Ep_return_node_d σ η u y := readₛ ep_return_node_sat_l Z.1 .. 
  obtain_dep ⟨f,hf,fs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := Y)
    (fun u hu => by
      obtain_dep ⟨_,B,_,_,g,_,hB,eg,gs⟩ := atNode u hu
      obtain_dep ⟨y,_,by'⟩ := eg.1.1.2.2 B hB
      exact ⟨y,(sat u y).mpr ((gs y).mp by')⟩)
    (fun u hu x y hx hy => by
      obtain_dep ⟨_,B,_,_,g,_,_,eg,gs⟩ := atNode u hu
      exact eg.1.1.1.2 B x y ((gs x).mpr ((sat u x).mp hx)) ((gs y).mpr ((sat u y).mp hy)))
    (fun u y hu hy => by
      obtain_dep ⟨_,_,_,_,g,_,_,eg,gs⟩ := atNode u hu
      exact eg.1.1.output_mem_of_pairMember ((gs y).mpr ((sat u y).mp hy)))
  have spec u y := (fs u y).trans (and_congr_right fun _ => sat u y)
  have any {u a B x g} (up : KPair_d M u a B) (ux : Rd_entry_d u x f)
      (h : M.mem g B) : ∃ a', Rd_entry_d a a' η ∧ Ee_value_d σ a' g x := by
    obtain_dep ⟨o,D,R,ao,_,mm,hB⟩ := ep_at_model_l Z models
      (system.toEp_graph_d.at_l (hf.input_mem_of_pairMember ux) up)
    obtain_dep ⟨D₀,R',e₀,me,ee,es,read⟩ := into a o ao
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I me mm
    exact read B x g ((es u B x up).mpr ⟨hB,((spec u x).mp ux).2⟩) h
  have comm u t x y (ut : Rd_entry_d u t T) (ux : Rd_entry_d u x f) (ty : Rd_entry_d t y f) : x = y := by
    obtain_dep ⟨a,B,up,hat⟩ := (system.nodes u).mp (hf.input_mem_of_pairMember ux)
    obtain_dep ⟨b,E,tp,_⟩ := (system.nodes t).mp (hf.input_mem_of_pairMember ty)
    obtain_dep ⟨o,D,R,ao,co,mc,hB⟩ := ep_at_model_l Z models hat
    obtain_dep ⟨_,_,_,⟨g,hg⟩,own⟩ := ep_representatives_l I Z.1 fam co mc hB
    obtain_dep ⟨m,n,r,h,hm,hn,hr,hb,cp,hh,pull⟩ := system.representatives u t a b B E up tp ut g hg
    obtain_dep ⟨a',aa,gx⟩ := any up ux hg
    obtain_dep ⟨b',bb,hy⟩ := any tp ty hh
    obtain_dep ⟨D,ds,_⟩ := pull.1
    obtain_dep ⟨E,es,_⟩ := pull.2.1
    obtain_dep ⟨D',a₀,dd,aa₀,ad⟩ := get hm cp.1 ds
    obtain_dep ⟨E',b₀,ee,bb₀,be⟩ := get hn hb es
    have ea := ret.1.1.1.2 a a₀ a' aa₀ aa
    have eb := ret.1.1.1.2 b b₀ b' bb₀ bb
    obtain_dep ⟨κ₁,κN,k₁⟩ := hj.1.1.2.2 κ source.cardinal_mem
    have lk := low.support_l Z source family coherent atoms normal hκ hL mx mn k₁
    obtain_dep ⟨κ',_,kk⟩ := ret.1.1.2.2 κ₁ κN
    have kσ := ((cut.2 κ κ').mp ((comp.2 κ κ').mpr ⟨κ₁,k₁,kk⟩)).2
    have nX := xt ω source.omega_mem n hn
    have rX := xt K source.finite.mem_l r (((source.finite_l kp) r).mpr ⟨m,hm,
      fn0_function_l kp (hr.mono_target_l (fun i hi => source.below i (hw.transitive kp n hn i hi)))⟩)
    have jnat := hj.natural_l Z hw xt nt mx mn source.omega_mem
    have jfix := hj.fixed_function_l Z hw xt nt mx mn (jnat m hm)
      (fun i hi => jnat i (hw.transitive kp m hm i hi)) nX rX hr
      (fun _ i ri => jnat i (hw.transitive kp n hn i (hr.bound_l ri).2))
    have wN := hj.1.1.output_mem_of_pairMember (hj.omega_l I Z hw xt nt mx mn source.omega_mem)
    have nat := ret.natural_l Z hw nt vt mn mv wN
    have rη := ret.fixed_function_l Z hw nt vt mn mv (nat m hm)
      (fun i hi => nat i (hw.transitive kp m hm i hi)) (ret.1.1.input_mem_of_pairMember (nat n hn))
      (hj.1.1.output_mem_of_pairMember jfix) hr
      (fun _ i ri => nat i (hw.transitive kp n hn i (hr.bound_l ri).2))
    have rσ := ((cut.2 r r).mp ((comp.2 r r).mpr ⟨r,jfix,rη⟩)).2
    have move := (ret.composition_l Z hw nt vt mn mv (nat m hm) (nat n hn) kk rη bb aa).mp
      (cp.retarget_l (hb.mono_target_l lk))
    exact ep_return_pull_l hZFC high mp yt my map hm hn hr kσ rσ ds es dd ee (ea ▸ ad) (eb ▸ be)
      move (own g hg).1 pull gx hy
  have cone a o D R (stage : Di_stage_d I A p B a o D R) :
      ∃ k, Smap_d I ω o e D Y k ∧ ∀ u y, Rd_entry_d u y k ↔ M.mem u D ∧ Rd_entry_d u y f := by
    obtain_dep ⟨u,hu⟩ := stage.1.2.1
    obtain_dep ⟨o₀,_,ao⟩ := codes.2.1 a (system.projection.bound_l ((stage.2.1 u).mp hu).2).2
    obtain_dep ⟨D₀,R₀,k,mk,ek,ks,_⟩ := into a o₀ ao
    obtain_dep ⟨s,_,es,_,ss,_⟩ := ep_tag_l Z hw system.codes system.nodes system.index
      system.toEg_graph_d.label_l system.toEg_graph_d.relation_l stage ao mk
    obtain_dep ⟨l,el,ls⟩ := smap_comp_l I Z es ek
    refine ⟨l,el,fun u y => (ls u y).trans (and_congr_right fun hu => ?_)⟩
    constructor
    · rintro ⟨E,ue,ey⟩
      exact (spec u y).mpr ⟨((stage.2.1 u).mp hu).1,((ks u E y ((ss u E).mp ue).2).mp ey).2⟩
    · intro uy
      obtain_dep ⟨E,hE,ue⟩ := es.1.1.2.2 u hu
      exact ⟨E,ue,(ks u E y ((ss u E).mp ue).2).mpr ⟨hE,((spec u y).mp uy).2⟩⟩
  obtain_dep ⟨g,eg,law,_⟩ := di_factor_elementary_l Z hw system.diagram limit elem mdl my.1
    (fn0_of_function_l kp hf) comm cone
  have wf := wf_of_map_l Z ((it_wf_mem_l kp my).read_l I my.1) (fn0_of_function_l kp eg.1.1)
    (fun x y a b xy xa yb => (eg.relation_l I Z hw mdl my.1 xa yb).mp xy)
  obtain_dep ⟨_,b₀,i,U,e₀,h,l,S₀,j₀,mp₀,ei,constants,ht,wc,bj,mu,ec,_,inv,eh,ej,js,_⟩ :=
    ep_collapse_l Z high fam system limit mdl elem wf
  obtain_dep ⟨eb,_⟩ := smem_unique_l I Z.1 mp₀ mp
  subst b₀
  obtain_dep ⟨τ,et,ts⟩ := smap_comp_l I Z eh eg
  have root x y (xy : Rd_entry_d x y σ) : ∃ z, Rd_entry_d x z j₀ ∧ Rd_entry_d z y τ := by
    have xP := map.1.1.input_mem_of_pairMember xy
    obtain_dep ⟨E,_,xi⟩ := ei.1.1.2.2 x xP
    obtain_dep ⟨u,a,B,f,D,_,sf,co,hf,up,uq⟩ := constants x E xi
    have repr : Ep_repr_d q a f E := ⟨u,B,up,hf,uq⟩
    obtain_dep ⟨fP,n,hn,ha,D',ds,fn⟩ := repr.source_l Z fam system limit
    have eD := fn.domain_eq_l Z.1 (sf.function_l pt)
    subst D'
    obtain_dep ⟨D',a',dd,aa,ad⟩ := get hn ha ds
    obtain_dep ⟨F,_,ff⟩ := map.1.1.2.2 f fP
    have ca := rs_constant_image_l Z hw pt yt mp my map dd xy ff co
    have Eg := law u E y uq ((spec u y).mpr ⟨(limit.projection.bound_l uq).1,
      (ep_return_node_pair_l up).mpr ⟨a',f,hf,aa,F,ff,ca a' ad⟩⟩)
    obtain_dep ⟨z,_,ez⟩ := ec.1.1.2.2 E (ei.1.1.output_mem_of_pairMember xi)
    exact ⟨z,(js x z).mpr ⟨xP,E,xi,ez⟩,
      (ts z y).mpr ⟨ec.1.1.output_mem_of_pairMember ez,E,(inv E z).mpr ez,Eg⟩⟩
  have square : It_comp_d j₀ τ σ := by
    refine ⟨map.1.1.1.1,fun x y => ⟨root x y,?_⟩⟩
    rintro ⟨t,xt,ty⟩
    obtain_dep ⟨y',_,xy⟩ := map.1.1.2.2 x (ej.1.1.input_mem_of_pairMember xt)
    obtain_dep ⟨t',xt',ty'⟩ := root x y' xy
    have e := ej.1.1.1.2 x t t' xt xt'
    have e₁ := et.1.1.1.2 t y y' ty (e.symm ▸ ty')
    exact e₁.symm ▸ xy
  -- 返回像完全由旧高层函数在已选低层种子上的值决定。
  have image y : (∃ x, Rd_entry_d x y τ) ↔ Nm_seed_image_d ω κ L P σ η y := by
    constructor
    · rintro ⟨x,xy⟩
      obtain_dep ⟨_,E,_,Ey⟩ := (ts x y).mp xy
      obtain_dep ⟨n,a,D,t,hn,aJ,fa,ds,ht,ft,u,B,pu,tB,uE⟩ :=
        ep_repr_surjective_l Z fam system limit (eg.1.1.input_mem_of_pairMember Ey)
      obtain_dep ⟨z,_,uz⟩ := hf.2.2 u (limit.projection.bound_l uE).1
      have eq := eg.1.1.1.2 E z y (law u E z uE uz) Ey
      obtain_dep ⟨a',aa,ay⟩ := any pu (eq ▸ uz) tB
      obtain_dep ⟨_,_,_,inj⟩ := (system.indices a).mp aJ
      exact_pack ⟨a,a',n,D,t,hn,fa,inj,ds,ht,ft,aa,ay⟩
    · rintro ⟨a,a',n,D,t,hn,fa,inj,ds,ht,ft,aa,ay⟩
      obtain_dep ⟨E,hE,u,B,pu,tB,uE⟩ :=
        ep_repr_exists_l Z fam system limit ((system.indices a).mpr ⟨n,hn,fa,inj⟩) fa ds ht ft
      have uy := (spec u y).mpr ⟨(limit.projection.bound_l uE).1,
        (ep_return_node_pair_l pu).mpr ⟨a',t,tB,aa,ay⟩⟩
      obtain_dep ⟨x,hx,Ex⟩ := ec.1.1.2.2 E hE
      exact ⟨x,(ts x y).mpr ⟨hx,E,(inv E x).mpr Ex,law u E y uE uy⟩⟩
  refine_pack ⟨l,U,S₀,j₀,τ,mu,ht,⟨P,R₀,U,S₀,J,O,Z₀,A,p,T,B,q,c₁,C,R₁,i,e₀,
    mp,mu,system,limit,mdl,wc,bj,ec,ei,constants,ej,
    ⟨ej.1.1.1.1,fun x y => (js x y).trans
      ⟨And.right,fun ⟨z,ix,ez⟩ => ⟨ei.1.1.input_mem_of_pairMember ix,z,ix,ez⟩⟩⟩⟩,et,square,?_,image⟩

  -- 种子本身用对应分量的恒等代表实现。
  rintro a a' ⟨n,hn,ha,inj⟩ aa
  have aJ := (system.indices a).mpr ⟨n,hn,ha,inj⟩
  obtain_dep ⟨D,dP,ds⟩ := high.space_l Z hn
  obtain_dep ⟨D',b,dd,ab,bd⟩ := get hn ha ds
  have ad : M.mem a' D' := ret.1.1.1.2 a b a' ab aa ▸ bd
  obtain_dep ⟨r,_,rr,ri⟩ := sc_identity_l Z hw pt mp high.theory (pt ω high.omega_mem n hn)
  obtain_dep ⟨g,hg,gg,gi⟩ := sc_identity_l Z hw pt mp high.theory dP
  have diag {L t} (ft : Fn0_d n L t) : Cp0_d n n L r t t := ⟨ft,fun i hi => by
    obtain_dep ⟨x,hx,ix⟩ := ft.2.1 i hi
    exact ⟨i,hi,x,hx,(ri i i).mpr ⟨hi,rfl⟩,ix,ix⟩⟩
  have fix := (ep_seed_collapse_l Z high hκ.transitive hL.transitive fam coh atoms
    (normal.transfer_l Z source high (fun n D B hn hD sub h => (agree n D B hn hD sub).mpr h))
    system limit wc (fn0_of_function_l kp bj.1.1)).2
  have av := ep_tuple_value_l hZFC high fam coh system limit mdl ht mu ec fix aJ hn hn ha rr (diag ha)
    ds ds hg gg (fun s t st => ((gi s t).mp st).2 ▸ diag ((ds s).mp ((gi s t).mp st).1))
  obtain_dep ⟨E,⟨u,B,up,hgB,uq⟩,ea⟩ := av
  obtain_dep ⟨g',_,fg⟩ := map.1.1.2.2 g hg
  let φ : Formula 1 2 := Formula.forallMem (.bound 1) (rd_entry0_m .newest .newest (.bound 1))
  have tr := smap_delta_l I Z hw pt yt mp my map φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (rd_entry0_delta_l ..)) ⟨Fin.cases g (fun _ => D),fun _ => D⟩
    ⟨Fin.cases g' (fun _ => D'),fun _ => D'⟩ (Fin.cases fg (fun _ => dd))
  simp only [φ,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at tr
  have id' : ∀ x, M.mem x D' → Rd_entry_d x x g' := tr.mp (fun x hx => (gi x x).mpr ⟨hx,rfl⟩)
  have eg := law u E a' uq ((spec u a').mpr ⟨(limit.projection.bound_l uq).1,
    (ep_return_node_pair_l up).mpr ⟨a',g,hgB,aa,g',fg,id' a' ad⟩⟩)
  exact (ts a a').mpr ⟨ec.1.1.output_mem_of_pairMember ea,E,(inv E a).mpr ea,eg⟩

end YesMetaZFC.SetTheory.LargeCardinal
