import YesMetaZFC.SetTheory.Pmax.Closure.StageRunSyntax

/-! # 原下降链行表的零阶段模型列与共同恒等箭头 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section Native
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

private set_predicate Cl_root_column_d / cl_root_column_m (ω α T N i p) in M using K,K.1,I :=
  ⟪∃ Q G e c Y R, rd_entry0_sat_l(i,Y,N) ∧ Smem_d(c,Y,R) ∧ kpair0_sat_l(p,Q,G) ∧
    it_diagram_kp_sat_l(ω,α,T,Q,G) ∧
    (∀ t d, rd_entry0_sat_l(t,d,Q) ↔ t ∈ α ∧ Formula.satisfies_extensionalEq_iff_eq(d,c)) ∧
    (∀ t s g, It_map_d(G,t,s,g) ↔ rd_entry0_sat_l(t,s,T) ∧ Formula.satisfies_extensionalEq_iff_eq(g,e)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,e) ↔ x ∈ Y ∧ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

/-- 末行的高度与参数属于实际箭头的值域，从原档案的有界函数检查读出。 -/
theorem Cl_countable_rows_native_d.root_fields_l {ω z δ a E F N J X : M.Domain}
    (h : Cl_countable_rows_native_d K ω z δ a E F N J X) {i Y} (iy : Rd_entry_d i Y N) :
    ∃ c R, M.TransitiveSet Y ∧ Smem_d I c Y R ∧ M.mem δ Y ∧ M.mem a Y := by
  obtain_dep ⟨_,fd,nf,nd,_,_,valid,_,_⟩ := h.1
  obtain_dep ⟨r,ir⟩ := (fd i).mp ((nd i).mpr ⟨Y,iy⟩)
  obtain_dep ⟨p,v,_,_,record,iv,_⟩ := valid i r ir
  have eq := nf.2 i (v 12) Y iv iy
  subst Y
  obtain_dep ⟨cert,_,_,ha,edge,_,_,_,_,_⟩ := record
  obtain_dep ⟨hist,len,ini,tip,chart,map,_,pa,_⟩ := cert
  have ⟨tr,sm⟩ := (co_member0_iff_l K).mp chart
  have hz := hist.1.2.1.bound_l ini
  have hl := hist.1.2.1.bound_l tip
  obtain_dep ⟨r,_,rf⟩ := it_map0_iff_l.mp map
  have fB := (hist.1.2.2.1.bound_l rf).2
  obtain_dep ⟨D,dB,R,rB,root,_⟩ := hist.2.1 (v 6) hz.1 (v 9) hz.2 ini
  obtain_dep ⟨W,wB,S,sB,last,_⟩ := hist.2.1 (v 10) len.predecessor_mem (v 11) hl.2 tip
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I ((co_member0_iff_l K).mp last).2.1 sm.1
  have fn := (hist.2.2.1 (v 6) hz.1 (v 10) len.predecessor_mem (v 9) hz.2 D dB R rB
    (v 11) hl.2 (v 12) wB (v 13) sB (v 14) fB ini root tip last map).1
  exact_pack ⟨v 11,v 13,tr,sm,(fn.bound_l edge).2,ha ▸ (fn.bound_l pa).2⟩

/-- 原下降链的内部行表经同时统一化给出零阶段，全列共用同一个恒等图。 -/
theorem cl_root_run_native_l {ω Ω z δ a E F N J X B : M.Domain}
    (h : Cl_countable_rows_native_d K ω z δ a E F N J X) (codes : Scode_d I ω B)
    (choose : ∀ (φ : BinarySchema 4) (ρ : Env M 4),
      (∀ i, M.mem i ω → ∃ p, φ.denote ρ i p) →
      ∃ C U, Fn0_d ω U C ∧ ∀ i p, Rd_entry_d i p C → φ.denote ρ i p)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (δΩ : M.mem δ Ω) :
    ∃ α T Qs Gs H As L e S p, M.SuccessorOf α z ∧ Cl_stage_run_native_d K ω Ω z E α T Qs Gs H As L S ∧
      Rd_entry_d z δ H ∧ Rd_entry_d z a As ∧ It_map_d L z z e ∧
      Rt_tuple_d (fun i : Fin 6 => [δ,a,F,N,J,X].get i) p ∧ Rd_entry_d z p S ∧
      ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d z c Q ∧ Smem_d I c Y R := by
  obtain_dep ⟨_,_,_,nd,_,jd,_,link,union⟩ := h.1
  obtain_dep ⟨o,eo,ow⟩ := hw.1.1
  have eq := K.1.eq_of_same_members o z (fun x => iff_of_false (eo x) (zero x))
  have oz := (hw.isOrdinal K).mem (eq ▸ ow)
  obtain ⟨α,hα⟩ := KP.exists_successor K z
  have ord := KP.successor_isOrdinal K oz hα
  have one {t} (ht : M.mem t α) : t = z :=
    ((hα t).mp ht).elim (fun e => (zero t e).elim) (K.1.eq_of_same_members t z)
  obtain_dep ⟨T,order,tr,_⟩ := it_linear_order_l K ord
  obtain_dep ⟨P,hP⟩ := KP.exists_singleton K δ
  obtain_dep ⟨H,hH,hr⟩ := fn0_constant_l K (A := α) ((hP δ).mpr rfl)
  obtain_dep ⟨B,hB⟩ := KP.exists_singleton K a
  obtain_dep ⟨As,asf,ar⟩ := fn0_constant_l K (A := α) ((hB a).mpr rfl)
  obtain_dep ⟨e,_,es⟩ := fn0_identity_l K X
  obtain_dep ⟨V,hV⟩ := KP.exists_singleton K e
  obtain_dep ⟨L,lf,lv⟩ := fn0_constant_l K (A := T) ((hV e).mpr rfl)
  have common t s f : It_map_d L t s f ↔ Rd_entry_d t s T ∧ f = e := by
    exact ⟨fun ⟨r,tag,rf⟩ => ⟨⟨r,tag,((lv r f).mp rf).1⟩,((lv r f).mp rf).2⟩,
      fun ⟨⟨r,tag,rt⟩,eq⟩ => ⟨r,tag,(lv r f).mpr ⟨rt,eq⟩⟩⟩
  let φ : BinarySchema 4 := {
    code := closedₛ cl_root_column_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,α,T,N].get i,fun _ => T⟩
  have sat i p : φ.denote ρ i p ↔ ∃ Q G e c Y R, Rd_entry_d i Y N ∧ Smem_d I c Y R ∧ KPair_d M p Q G ∧
      It_diagram_d I ω α T Q G ∧ (∀ t d, Rd_entry_d t d Q ↔ M.mem t α ∧ d = c) ∧
      (∀ t s g, It_map_d G t s g ↔ Rd_entry_d t s T ∧ g = e) ∧
      ∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y := by
    simp only [φ,schema_eval,cl_root_column_sat_l K,Cl_root_column_d]
    rfl
  obtain_dep ⟨C,_,cf₀,cr⟩ := choose φ ρ (fun i iw => by
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    obtain_dep ⟨c,R,_,sm,_,_⟩ := h.root_fields_l K iy
    obtain_dep ⟨Q,G,f,d,qs,gs,rs⟩ := it_constant_diagram_kp_l K codes order sm.1
    obtain_dep ⟨p,tag⟩ := (I).total Q G
    exact ⟨p,(sat i p).mpr ⟨Q,G,f,c,Y,R,iy,sm,tag,d,qs,gs,rs⟩⟩)
  have cf := fn0_function_l K cf₀
  obtain_dep ⟨Qs,qf,qd,qr⟩ := cl_pair_column_l K cf.1 cf.2.1 false
  obtain_dep ⟨Gs,gf,gd,gr⟩ := cl_pair_column_l K cf.1 cf.2.1 true
  have col i Q G (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) : ∃ f c Y R,
      Rd_entry_d i Y N ∧ Smem_d I c Y R ∧ It_diagram_d I ω α T Q G ∧
      (∀ t d, Rd_entry_d t d Q ↔ M.mem t α ∧ d = c) ∧
      (∀ t s g, It_map_d G t s g ↔ Rd_entry_d t s T ∧ g = f) ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ x = y := by
    obtain_dep ⟨p,ip,pq⟩ := (qr i Q).mp iq
    obtain_dep ⟨p',ip',pg⟩ := (gr i G).mp ig
    have eq := cf.1.2 i p' p ip' ip
    subst p'
    obtain_dep ⟨Q₀,G₀,f,c,Y,R,iy,sm,tag,d,qs,gs,fs⟩ := (sat i p).mp (cr i p ip)
    have hq : Q = Q₀ := (rp_proj_pair_l K.1 tag false).mp pq
    have hg : G = G₀ := (rp_proj_pair_l K.1 tag true).mp pg
    subst Q G
    exact_pack ⟨f,c,Y,R,iy,sm,d,qs,gs,fs⟩
  have charts i Q (iq : Rd_entry_d i Q Qs) :
      ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d z c Q ∧ Smem_d I c Y R := by
    obtain_dep ⟨G,ig⟩ := (gd i).mp ((qd i).mpr ⟨Q,iq⟩)
    obtain_dep ⟨_,c,Y,R,iy,sm,_,qs,_,_⟩ := col i Q G iq ig
    exact_pack ⟨c,Y,R,iy,(qs z c).mpr ⟨hα.predecessor_mem,rfl⟩,sm⟩
  have row_into {i Y} (iy : Rd_entry_d i Y N) : M.MemberSubset Y X :=
    fun x hx => (union x).mpr ⟨i,(nd i).mpr ⟨Y,iy⟩,Y,iy,hx⟩
  have row_member {i Y} (iy : Rd_entry_d i Y N) : M.mem Y X := by
    have iw := (nd i).mpr ⟨Y,iy⟩
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨U,iu⟩ := (jd i).mp iw
    obtain_dep ⟨W,lW⟩ := (nd l).mp lw
    obtain_dep ⟨V,lV⟩ := (jd l).mp lw
    exact row_into lW Y (link i l Y W U V s.predecessor_mem iy iu lW lV).1
  have values i Q G t s g (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) (tg : It_map_d G t s g) :
      Rd_entry_d δ δ g ∧ (∀ x, M.mem x δ → Rd_entry_d x x g) ∧ Rd_entry_d a a g := by
    obtain_dep ⟨f,_,Y,_,iy,_,_,_,gs,fs⟩ := col i Q G iq ig
    have eq := ((gs t s g).mp tg).2
    obtain_dep ⟨_,_,tr,_,δY,aY⟩ := h.root_fields_l K iy
    exact ⟨eq.symm ▸ (fs δ δ).mpr ⟨δY,rfl⟩,
      fun x xδ => eq.symm ▸ (fs x x).mpr ⟨tr δ δY x xδ,rfl⟩,eq.symm ▸ (fs a a).mpr ⟨aY,rfl⟩⟩
  let w : Fin 6 → M.Domain := fun i => [δ,a,F,N,J,X].get i
  obtain_dep ⟨p,wp⟩ := rt_tuple_exists_l K w
  obtain_dep ⟨P,hP⟩ := KP.exists_singleton K p
  obtain_dep ⟨S,sfn,sread⟩ := fn0_constant_l K (A := α) ((hP p).mpr rfl)
  have sf := fn0_function_l K sfn
  have packages : Cl_stage_packages_d K ω z E α Qs H As S := by
    refine ⟨sf.1,sf.2.1,?_⟩
    intro t r tr
    obtain ⟨ht,rfl⟩ := (sread t r).mp tr
    exact_pack ⟨w,wp,(hr t δ).mpr ⟨ht,rfl⟩,(ar t a).mpr ⟨ht,rfl⟩,h,one ht ▸ charts⟩
  have af := fn0_function_l K asf
  have hf := fn0_function_l K hH
  have lg := fn0_function_l K lf
  refine_pack ⟨α,T,Qs,Gs,H,As,L,e,S,p,hα,
    ⟨qf,qd,gf,gd,af.1,af.2.1,?_,packages,?_,?_,?_,?_,?_,?_,hf.1,hf.2.1,lg.1,lg.2.1,?_,?_,?_⟩,
    (hr z δ).mpr ⟨hα.predecessor_mem,rfl⟩,(ar z a).mpr ⟨hα.predecessor_mem,rfl⟩,
    (common z z e).mpr ⟨order.refl z hα.predecessor_mem,rfl⟩,wp,(sread z p).mpr ⟨hα.predecessor_mem,rfl⟩,charts⟩
  · intro i Q G iq ig
    obtain_dep ⟨_,_,_,_,_,_,d,_⟩ := col i Q G iq ig
    exact d
  · intro i l Q G Q' G' iq ig lq lg t s f g tf tg
    obtain_dep ⟨f₀,c,Y,R,iy,sm,_,qs,gs,fs⟩ := col i Q G iq ig
    obtain_dep ⟨g₀,d,V,S,iv,sn,_,qv,gv,vs⟩ := col l Q' G' lq lg
    have f₁ := ((gs t s f).mp tf).2
    have g₁ := ((gv t s g).mp tg).2
    refine ⟨e,(common t s e).mpr ⟨((gs t s f).mp tf).1,rfl⟩,?_⟩
    intro c' Y' R' d' V' S' tc td my mv
    have eqY := (smdl_unique_l I (((qs t c').mp tc).2 ▸ my) sm.1).1
    have eqV := (smdl_unique_l I (((qv t d').mp td).2 ▸ mv) sn.1).1
    have one {i W f : M.Domain} (iw : Rd_entry_d i W N)
        (fs : ∀ x y, Rd_entry_d x y f ↔ M.mem x W ∧ x = y) x y :
        Rd_entry_d x y f ↔ M.mem x W ∧ Rd_entry_d x y e := (fs x y).trans
      ⟨fun ⟨xW,eq⟩ => ⟨xW,(es x y).mpr ⟨row_into iw x xW,eq⟩⟩,fun ⟨xW,xy⟩ => ⟨xW,((es x y).mp xy).2⟩⟩
    exact ⟨f₁.symm ▸ eqY.symm ▸ one iy fs,g₁.symm ▸ eqV.symm ▸ one iv vs⟩
  · intro i Q t s j c Y R d V S iq tj tc sd sy sv
    obtain_dep ⟨G,ig⟩ := (gd i).mp ((qd i).mpr ⟨Q,iq⟩)
    obtain_dep ⟨_,c₀,Y₀,R₀,iy,sm,_,qs,_,_⟩ := col i Q G iq ig
    have eY := (smdl_unique_l I (((qs t c).mp tc).2 ▸ sy) sm.1).1
    have eV := (smdl_unique_l I (((qs s d).mp sd).2 ▸ sv) sm.1).1
    exact ((common t s j).mp tj).2.symm ▸ eY.symm ▸ eV.symm ▸ (es Y₀ Y₀).mpr ⟨row_member iy,rfl⟩
  · intro i G t s g k l ig tg tk sl
    obtain_dep ⟨Q,iq⟩ := (qd i).mp ((gd i).mpr ⟨G,ig⟩)
    exact ((hr t k).mp tk).2.symm ▸ ((hr s l).mp sl).2.symm ▸ (values i Q G t s g iq ig tg).1
  · intro i G t s g k ig tg tk x xk
    obtain_dep ⟨Q,iq⟩ := (qd i).mp ((gd i).mpr ⟨G,ig⟩)
    exact (values i Q G t s g iq ig tg).2.1 x (((hr t k).mp tk).2 ▸ xk)
  · intro i G t s g b d ig tg tb sd
    obtain_dep ⟨Q,iq⟩ := (qd i).mp ((gd i).mpr ⟨G,ig⟩)
    exact ((ar t b).mp tb).2.symm ▸ ((ar s d).mp sd).2.symm ▸ (values i Q G t s g iq ig tg).2.2
  · intro t s hs ts
    exact (zero t (one hs ▸ ts)).elim
  · intro t f tf x y xy
    exact ((es x y).mp (((common t t f).mp tf).2 ▸ xy)).2
  · intro t k tk
    exact ((hr t k).mp tk).2.symm ▸ δΩ
  · intro t s k l ts tk sl
    exact (zero t (one ((hr s l).mp sl).1 ▸ ts)).elim

end Native

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 背景的零阶段调用同一原生构造，再恢复原先的外部运行语义。 -/
theorem Cl_limit_row_table_d.root_run_l {ω Ω z δ a E F N J X : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (δΩ : M.mem δ Ω) :
    ∃ α T Qs Gs H As L e, M.SuccessorOf α z ∧ Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E ∧
      Rd_entry_d z δ H ∧ Rd_entry_d z a As ∧ It_map_d L z z e ∧
      ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d z c Q ∧ Smem_d I c Y R := by
  obtain_dep ⟨_,codes⟩ := scode_exists_l I Z hw
  obtain_dep ⟨α,T,Qs,Gs,H,As,L,e,_,_,len,run,zδ,za,ze,_,_,charts⟩ :=
    cl_root_run_native_l K (h.native_table_l CM) codes (fun φ ρ total => by
      obtain_dep ⟨U,C,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω total
      exact ⟨C,U,fn0_of_function_l K fn,read⟩) hw zero δΩ
  obtain_dep ⟨qf,qd,gf,gd,af,ad,diag,_,comm,carrier,move,fix,param,lin,hf,hd,lf,ld,diagonal,small,strict⟩ := run
  refine_pack ⟨α,T,Qs,Gs,H,As,L,e,len,⟨⟨⟨qf,qd⟩,⟨gf,gd⟩,⟨af,ad⟩,diag,?_,comm,carrier,move,fix,param⟩,
    lin,⟨hf,hd⟩,⟨lf,ld⟩,diagonal,small,strict⟩,zδ,za,ze,charts⟩
  intro t ht
  have eq := ((len t).mp ht).elim (fun tz => (zero t tz).elim) (K.1.eq_of_same_members t z)
  subst t
  exact_pack ⟨δ,a,F,N,J,X,h,zδ,za,charts⟩

end YesMetaZFC.SetTheory.Pmax
