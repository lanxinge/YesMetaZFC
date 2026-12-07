import YesMetaZFC.SetTheory.Pmax.Condition.OrderRows

/-! # 在加强模型内恢复完整的过渡图和泛型表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 逐项已有的原函数值可用有界判据收集成同一个实际函数图。 -/
private theorem co_bounded_table_inside_l {c E R D F : M.Domain}
    (tr : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (dE : M.mem D E) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I D F)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) E)
    (read : ∀ x y, M.mem x D → (φ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y F))
    (inside : ∀ x y, M.mem x D → Rd_entry_d x y F → M.mem y E) :
    M.mem F E := by
  obtain_dep ⟨U,uE,coll⟩ := il_delta_collect_l Z src tr k φ ρ params dE (fun x xd => by
    obtain_dep ⟨y,xy⟩ := (dom x).mp xd
    exact ⟨y,inside x y xd xy,(read x y xd).mpr xy⟩)
  obtain_dep ⟨P,prod⟩ := rd_fun_exists_l kp .prod D U U
  have pE := il_kp_rudimentary_l Z src tr k .prod D U U dE uE uE P prod
  let e : Fin (n+2) → Fin (n+5) := Fin.cases 0 (Fin.cases 1 (fun i => ⟨i.val + 5,by omega⟩))
  let body : Formula 1 (n+3) := Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
    (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (φ.code.erase.rename e)))
  have c : body.FreeClosed := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename e φ.code.erase).mpr φ.code.closed⟩
  let δ : Delta0UnarySchema (n+2) := {
    code := closedₛ[c] body
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.rename_l e))) }
  let η := (ρ.push U).push D
  have env p x y : (((η.push p).push x).push y).reindex e = (ρ.push x).push y := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  have sat p : δ.toUnarySchema.denote η p ↔ ∃ x, M.mem x D ∧ ∃ y, M.mem y U ∧ KPair_d M p x y ∧
      φ.toBinarySchema.denote ρ x y := by
    apply (UnarySchema.read_open _ _ η p).trans
    simp only [body, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, kpair0_sat_l Z.1,
      Formula.satisfies_rename, env, BinarySchema.denote_iff]
    rfl
  obtain_dep ⟨B,bE,cut⟩ := il_delta_separate_l Z src tr k δ η (Fin.cases dE (Fin.cases uE params)) pE
  have eq : B = F := Z.1.eq_of_same_members B F fun p => ⟨fun pb => by
    obtain_dep ⟨x,xd,y,_,pxy,h⟩ := (sat p).mp ((cut p).mp pb).2
    obtain_dep ⟨q,qxy,qF⟩ := (read x y xd).mp h
    exact kpair_unique_l M Z.1 qxy pxy ▸ qF,fun pf => by
    obtain_dep ⟨x,y,pxy⟩ := fn.1 p pf
    have xy : Rd_entry_d x y F := ⟨p,pxy,pf⟩
    have xd := (dom x).mpr ⟨y,xy⟩
    obtain_dep ⟨v,vu,h⟩ := coll x xd
    have eq := fn.2 x v y ((read x v xd).mp h) xy
    have yu := eq ▸ vu
    exact (cut p).mpr ⟨(prod p).mpr ⟨x,y,xd,yu,pxy⟩,(sat p).mpr ⟨x,xd,y,yu,pxy,(read x y xd).mpr xy⟩⟩⟩
  exact eq ▸ bE

private set_predicate Co_tail_row0_d / co_tail_row0_m (J B i X f) in M using (Extensional M) :=
  ⟪∃ p ∈ B, ∃ d ∈ B, ∃ R ∈ B, rd_entry0_sat_l(i,p,J) ∧ kpair0_sat_l(p,d,f) ∧ kpair0_sat_l(d,X,R)⟫

private theorem co_tail_row0_delta_l {n} (J B i X f : Term n) :
    (co_tail_row0_m J B i X f).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))))

/-- 联合表的三层坐标都可在加强模型内用同一个集合界住。 -/
private theorem co_tail_support_l {J c E R : M.Domain} (tr : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (jE : M.mem J E) :
    ∃ B, M.mem B E ∧ ∀ i p d f X R, Rd_entry_d i p J → KPair_d M p d f → KPair_d M d X R →
      M.mem X B ∧ M.mem f B ∧ Co_tail_row0_d J B i X f := by
  have close := il_kp_rudimentary_l Z src tr k
  have twice {U} (uE : M.mem U E) :
      ∃ V, M.mem V E ∧ ∀ p x y, M.mem p U → KPair_d M p x y → M.mem x V ∧ M.mem y V := by
    obtain_dep ⟨D,un⟩ := KP.exists_union kp U
    have dE := close .union U U U uE uE uE D un
    obtain_dep ⟨V,un'⟩ := KP.exists_union kp D
    have vE := close .union D D D dE dE dE V un'
    refine ⟨V,vE,fun p x y pu pair => ?_⟩
    have part q (hq : q = x ∨ q = y) : M.mem q V := by
      obtain_dep ⟨s,sp,qs⟩ := (kpair_union_l M pair q).mpr hq
      exact (un' q).mpr ⟨s,(un s).mpr ⟨p,pu,sp⟩,qs⟩
    exact ⟨part x (.inl rfl),part y (.inr rfl)⟩
  have join {U V} (uE : M.mem U E) (vE : M.mem V E) :
      ∃ B, M.mem B E ∧ M.MemberSubset U B ∧ M.MemberSubset V B := by
    obtain_dep ⟨D,d⟩ := KP.exists_pair kp U V
    have dE := close .pair U V U uE vE uE D d
    obtain_dep ⟨B,un⟩ := KP.exists_union kp D
    exact ⟨B,close .union D D D dE dE dE B un,
      fun x xu => (un x).mpr ⟨U,(d U).mpr (.inl rfl),xu⟩,
      fun x xv => (un x).mpr ⟨V,(d V).mpr (.inr rfl),xv⟩⟩
  obtain_dep ⟨U,r⟩ := rd_fun_exists_l kp .range J J J
  have uE := close .range J J J jE jE jE U r
  obtain_dep ⟨V,vE,pairV⟩ := twice uE
  obtain_dep ⟨W,wE,pairW⟩ := twice vE
  obtain_dep ⟨D,dE,ud,vd⟩ := join uE vE
  obtain_dep ⟨B,bE,db,wb⟩ := join dE wE
  refine ⟨B,bE,fun i p d f X R ip pf dr => ?_⟩
  have pu := (r p).mpr ⟨i,ip⟩
  obtain_dep ⟨dv,fv⟩ := pairV p d f pu pf
  obtain_dep ⟨xw,rw⟩ := pairW d X R dv dr
  exact_pack ⟨wb X xw,db f (vd f fv),p,db p (ud p pu),d,db d (vd d dv),R,wb R rw,ip,pf,dr⟩

/-- 用同一内部界读取联合表，实际模型和末腿仍由原迭代确定。 -/
private theorem co_tail_rows_l {ω α T N G l J c E R : M.Domain}
    (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (tr : M.TransitiveSet E) (src : Smem_d I c E R) (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (jE : M.mem J E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f) :
    ∃ B, M.mem B E ∧
      (∀ i, M.mem i α → ∃ d X R f, Rd_entry_d i d N ∧ Smdl_d I d X R ∧ It_map_d G i l f ∧
        M.mem X B ∧ M.mem f B ∧ Co_tail_row0_d J B i X f) ∧
      ∀ i X f, Co_tail_row0_d J B i X f → ∃ d R, Rd_entry_d i d N ∧ Smdl_d I d X R ∧ It_map_d G i l f := by
  obtain_dep ⟨B,bE,cover⟩ := co_tail_support_l Z tr src k jE
  refine ⟨B,bE,?_,?_⟩
  · intro i iα
    obtain_dep ⟨d,X,R,id,sm⟩ := diag.model_l Z iα
    have il : Rd_entry_d i l T := by
      rcases (hα i).mp iα with lt | eq
      · exact linear i l hα.predecessor_mem lt
      · exact (Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l hα.predecessor_mem
    obtain_dep ⟨f,hf⟩ := diag.map_l Z il
    obtain_dep ⟨p,ip,pf⟩ := (read i d f).mpr ⟨iα,id,hf⟩
    exact_pack ⟨d,X,R,f,id,sm,hf,cover i p d f X R ip pf sm.1⟩
  · intro i X f h
    obtain_dep ⟨p,_,d,_,R,_,ip,pf,dr⟩ := h
    obtain_dep ⟨_,id,hf⟩ := (read i d f).mp ⟨p,ip,pf⟩
    obtain_dep ⟨Y,S,sm⟩ := diag.models i d id
    obtain_dep ⟨hy,hs⟩ := kpair_injective_l M sm.1 dr
    exact ⟨d,R,id,hy ▸ hs ▸ sm,hf⟩

private set_predicate Co_edge_read0_d / co_edge_read0_m (α W J B r g) in M using (Extensional M) :=
  ⟪∃ i ∈ α, ∃ j ∈ α, kpair0_sat_l(r,i,j) ∧
    ∃ X ∈ B, ∃ Y ∈ B, ∃ f ∈ B, ∃ h ∈ B,
      Co_tail_row0_d(J,B,i,X,f) ∧ Co_tail_row0_d(J,B,j,Y,h) ∧ fn0_sat_l(X,Y,g) ∧
      ∀ x ∈ X, ∀ y ∈ Y, rd_entry0_sat_l(x,y,g) ↔ ∃ z ∈ W,
        rd_entry0_sat_l(x,z,f) ∧ rd_entry0_sat_l(y,z,h)⟫

private theorem co_edge_read0_delta_l {n} (α W J B r g : Term n) :
    (co_edge_read0_m α W J B r g).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_)))
  refine .conj (co_tail_row0_delta_l ..) (.conj (co_tail_row0_delta_l ..) (.conj (fn0_delta_l ..) ?_))
  exact .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- 从末腿联合表收集整张原过渡图，包括恒等边和任意极限腿。 -/
theorem co_strength_arrow_table_inside_l {ω α T N G l b W S J c E R : M.Domain}
    (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (lb : Rd_entry_d l b N) (last : Smdl_d I b W S)
    (tr : M.TransitiveSet E) (src : Smem_d I c E R) (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (aE : M.mem α E) (tE : M.mem T E) (wE : M.mem W E) (jE : M.mem J E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f) : M.mem G E := by
  obtain_dep ⟨B,bE,rows,decode⟩ := co_tail_rows_l Z diag hα linear tr src k jE read
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ co_edge_read0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ co_edge_read0_delta_l .. }
  let ρ : Env M 4 := ⟨fun i => [α,W,J,B].get i,fun _ => B⟩
  have spec r g : φ.toBinarySchema.denote ρ r g ↔ Co_edge_read0_d α W J B r g := readₛ co_edge_read0_sat_l Z.1 ..
  have owned := co_strength_edge_inside_l Z diag hα linear lb last tr src k wE jE read
  refine co_bounded_table_inside_l Z tr src k tE diag.map_function diag.map_domain φ ρ
    (Fin.cases aE (Fin.cases wE (Fin.cases jE (Fin.cases bE (fun i => Fin.elim0 i))))) ?_ ?_
  · intro r g rt
    refine (spec r g).trans ⟨?_,?_⟩
    · rintro ⟨i,_,j,_,ij,X,_,Y,_,f,_,h,_,ix,jy,fn,eq⟩
      obtain_dep ⟨d,U,id,old,if₀⟩ := decode i X f ix
      obtain_dep ⟨e,V,je,new,jh⟩ := decode j Y h jy
      obtain ⟨g₀,rg⟩ := (diag.map_domain r).mp rt
      have edge : It_map_d G i j g₀ := ⟨r,ij,rg⟩
      have gm := diag.elementary i j g₀ d X U e Y V edge id je old new
      have fac := co_strength_edge_factor_l Z diag edge if₀ jh id je lb old new last
      have same : g = g₀ := fn.ext_l Z.1 (fn0_of_function_l kp gm.1.1) (fun x xX => by
        obtain_dep ⟨y,yY,xy⟩ := fn.2.1 x xX
        exact ⟨y,xy,(fac x y).mpr ((eq x xX y yY).mp xy)⟩)
      exact same.symm ▸ rg
    · intro rg
      obtain_dep ⟨i,j,ij⟩ := diag.order.relation r rt
      obtain ⟨iα,jα⟩ := diag.order.bound i j ⟨r,ij,rt⟩
      obtain_dep ⟨d,X,U,f,id,old,if₀,xB,fB,ix⟩ := rows i iα
      obtain_dep ⟨e,Y,V,h,je,new,jh,yB,hB,jy⟩ := rows j jα
      have edge : It_map_d G i j g := ⟨r,ij,rg⟩
      have gm := diag.elementary i j g d X U e Y V edge id je old new
      have fac := co_strength_edge_factor_l Z diag edge if₀ jh id je lb old new last
      exact_pack ⟨i,iα,j,jα,ij,X,xB,Y,yB,f,fB,h,hB,ix,jy,fn0_of_function_l kp gm.1.1,fun x _ y _ => fac x y⟩
  · intro r g rt rg
    obtain_dep ⟨i,j,ij⟩ := diag.order.relation r rt
    exact owned i j g ⟨r,ij,rg⟩

private set_predicate Co_filter_values0_d / co_filter_values0_m (W X a r U) in M using (Extensional M) :=
  ⟪U ⊆ X ∧ ∀ x ∈ X, x ∈ U ↔ x ⊆ a ∧ ∃ y ∈ W, rd_entry0_sat_l(x,y,r) ∧ a ∈ y⟫

private theorem co_filter_values0_delta_l {n} (W X a r U : Term n) :
    (co_filter_values0_m W X a r U).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
    (.conj (.atom ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))))

private set_predicate Co_filter_read0_d / co_filter_read0_m (W Θ A J B i U) in M using (Extensional M) :=
  ⟪∃ k ∈ i, KP.succ0_sat_l(i,k) ∧ ∃ X ∈ B, ∃ r ∈ B, Co_tail_row0_d(J,B,k,X,r) ∧
    ∃ a ∈ Θ, (∀ x ∈ Θ, x ∈ a ↔ rd_entry0_sat_l(k,x,A)) ∧ Co_filter_values0_d(W,X,a,r,U)⟫

private theorem co_filter_read0_delta_l {n} (W Θ A J B i U : Term n) :
    (co_filter_read0_m W Θ A J B i U).IsDelta0 := by
  refine .existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _ (.existsMem _ ?_)))
  exact .conj (co_tail_row0_delta_l ..) (.existsMem _ (.conj
    (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) (co_filter_values0_delta_l ..)))

/-- 泛型表恰定义在后继阶段上。各行的旧临界点由末像表截取，
    再由原末腿在源模型中所有临界点子集上读取同一个滤子。 -/
theorem co_strength_filter_table_inside_l {ω α T N G l b W S J A Θ z c X R κ K P H e E L j : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T N G) (hα : M.SuccessorOf α l)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c N) (root : Co_row_d Z ω c X R κ K P)
    (stage : ∀ i, M.mem i α → ∃ d Y V, Rd_entry_d i d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y V)
    (steps : Il_input_successors_d Z ω α N G z κ K H) (limits : Il_input_limits_d Z α N G)
    (shape : ∀ i U, Rd_entry_d i U H → M.mem i α ∧ ∃ k, M.SuccessorOf i k)
    (lb : Rd_entry_d l b N) (last : Smem_d I b W S) (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j)
    (tr : M.TransitiveSet E) (src : Smem_d I e E L) (k : (smdl_structure_l I (R := L) src.1.2.1).Models KP)
    (aE : M.mem α E) (wE : M.mem W E) (jE : M.mem J E) (AE : M.mem A E) (θE : M.mem Θ E)
    (read : ∀ i d f, (∃ p, Rd_entry_d i p J ∧ KPair_d M p d f) ↔
      M.mem i α ∧ Rd_entry_d i d N ∧ It_map_d G i l f)
    (images : ∀ i y, Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f)
    (owned : ∀ i k U, M.mem i α → M.SuccessorOf i k → Rd_entry_d i U H → M.mem U E) :
    M.mem H E := by
  have lα := hα.predecessor_mem
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have ord := diag.order.ordinal
  obtain_dep ⟨B,bE,rows,decode⟩ := co_tail_rows_l Z diag hα linear tr src k jE read
  obtain_dep ⟨F,inc,trace,fixed⟩ := co_history_regular_l Z hw diag linear zero zc root stage steps limits
  have θord := inc.1.2 l lα Θ ((trace l Θ).mpr ⟨lα,j,zj,κΘ⟩)
  have prep i t (iα : M.mem i α) (si : M.SuccessorOf i t) :
      ∃ Y r a U, M.mem Y B ∧ M.mem r B ∧ Co_tail_row0_d J B t Y r ∧ M.mem a Θ ∧
        (∀ x, M.mem x Θ → (M.mem x a ↔ Rd_entry_d t x A)) ∧
        Rd_entry_d i U H ∧ Co_filter_values0_d W Y a r U := by
    have ti := si.predecessor_mem
    have tα := ord.transitive i iα t ti
    have il : Rd_entry_d i l T := by
      rcases (hα i).mp iα with lt | eq
      · exact linear i l lα lt
      · exact (Z.1.eq_of_same_members i l eq).symm ▸ diag.order.refl l lα
    have tl : M.mem t l := by
      rcases (hα i).mp iα with lt | eq
      · exact (ord.mem lα).transitive i lt t ti
      · exact (Z.1.eq_of_same_members i l eq) ▸ ti
    obtain_dep ⟨d,Y,V,r,td,rel,rt,yB,rB,look⟩ := rows t tα
    obtain_dep ⟨d',Y',V',td',trY,sm⟩ := stage t tα
    have eq := diag.model_function.2 t d' d td' td
    subst d'
    obtain_dep ⟨ey,ev⟩ := smdl_unique_l I sm.1 rel
    subst Y' V'
    obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα tα
    have mp := diag.elementary z t p c X R d Y V zp zc td root.model.1 sm.1
    have mr := diag.elementary t l r d Y V b W S rt td lb sm.1 last.1
    have mj := diag.elementary z l j c X R b W S zj zc lb root.model.1 last.1
    obtain_dep ⟨a,K',P',κa,_,pP,row⟩ := root.image_l Z hw trY sm mp
    have af := (trace t a).mpr ⟨tα,p,zp,κa⟩
    have aΘ := inc.2 t tα l lα tl a Θ af ((trace l Θ).mpr ⟨lα,j,zj,κΘ⟩)
    obtain_dep ⟨v,_,av⟩ := mr.1.1.2.2 a row.kappa_mem
    have aΘr : Rd_entry_d a Θ r :=
      (mj.1.1.1.2 κ v Θ (diag.comp z t l p r j zp rt zj κ a v κa av) κΘ) ▸ av
    have cut x (xΘ : M.mem x Θ) : M.mem x a ↔ Rd_entry_d t x A := by
      constructor
      · intro xa
        exact (images t x).mpr ⟨tα,r,x,rt,fixed t l r a x rt af xa⟩
      · intro ta
        obtain_dep ⟨_,g,y,hg,yx⟩ := (images t x).mp ta
        have yx : Rd_entry_d y x r := (diag.map_unique_l Z hg rt) ▸ yx
        have ya := (mr.member_l I Z hw sm last yx aΘr).mpr xΘ
        exact (mr.1.1.1.2 y y x (fixed t l r a y rt af ya) yx) ▸ ya
    obtain_dep ⟨U,iu,sub,seed⟩ := co_history_terminal_filter_l Z hw diag linear zero zc root stage steps limits
      t i l p r a P' si zp rt (linear t i iα ti) il κa pP
    refine_pack ⟨Y,r,a,U,yB,rB,look,aΘ,cut,iu,fun x xu => ((row.power x).mp (sub x xu)).1,fun x xy => ⟨?_,?_⟩⟩
    · intro xu
      obtain_dep ⟨y,yW,rxy⟩ := mr.1.1.2.2 x xy
      have xp := sub x xu
      exact ⟨((row.power x).mp xp).2,y,yW,rxy,(seed x y xp rxy).mpr xu⟩
    · rintro ⟨sub,y,_,rxy,ay⟩
      exact (seed x y ((row.power x).mpr ⟨xy,sub⟩) rxy).mp ay
  let σ : Delta0UnarySchema 0 := {
    code := closedₛ Formula.existsMem .newest (KP.succ0_m (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (KP.succ0_delta_l ..) }
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => α⟩
  obtain_dep ⟨D,dE,sep⟩ := il_delta_separate_l Z src tr k σ ξ (fun i => Fin.elim0 i) aE
  have ds i : M.mem i D ↔ M.mem i α ∧ ∃ t, M.SuccessorOf i t := by
    refine (sep i).trans (and_congr_right fun _ => ?_)
    have sat : σ.toUnarySchema.denote ξ i ↔ ∃ t, M.mem t i ∧ M.SuccessorOf i t := by
      simp only [σ,schema_eval,Formula.satisfies_existsMem_iff,KP.succ0_sat_l Z.1]
      rfl
    exact sat.trans ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,h.predecessor_mem,h⟩⟩
  have dom : M.IsDomainOf I D H := fun i => (ds i).trans ⟨fun ⟨iα,t,h⟩ =>
    (steps.2 i t iα h).imp fun _ p => p.1,fun ⟨U,iu⟩ => shape i U iu⟩
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ co_filter_read0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ co_filter_read0_delta_l .. }
  let ρ : Env M 5 := ⟨fun n => [W,Θ,A,J,B].get n,fun _ => B⟩
  have spec i U : φ.toBinarySchema.denote ρ i U ↔ Co_filter_read0_d W Θ A J B i U := readₛ co_filter_read0_sat_l Z.1 ..
  refine co_bounded_table_inside_l Z tr src k dE steps.1 dom φ ρ
    (Fin.cases wE (Fin.cases θE (Fin.cases AE (Fin.cases jE (Fin.cases bE (fun i => Fin.elim0 i)))))) ?_ ?_
  · intro i U iD
    obtain_dep ⟨iα,t,si⟩ := (ds i).mp iD
    obtain_dep ⟨Y,r,a,U₀,yB,rB,look,aΘ,cut,iu,actual⟩ := prep i t iα si
    refine (spec i U).trans ⟨?_,fun h => (steps.1.2 i U₀ U iu h) ▸
      ⟨t,si.predecessor_mem,si,Y,yB,r,rB,look,a,aΘ,cut,actual⟩⟩
    rintro ⟨t',_,si',Y',_,r',_,look',a',a'Θ,cut',test⟩
    have te := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem (ord.transitive i iα t si.predecessor_mem)) si si'
    subst t'
    obtain_dep ⟨d,V,td,sm,rt⟩ := decode t Y r look
    obtain_dep ⟨d',V',td',sm',rt'⟩ := decode t Y' r' look'
    have de := diag.model_function.2 t d' d td' td
    subst d'
    obtain_dep ⟨ey,ev⟩ := smdl_unique_l I sm' sm
    subst Y' V'
    have re := diag.map_unique_l Z rt' rt
    subst r'
    have ae : a' = a := Z.1.eq_of_same_members a' a fun x => ⟨fun xa => by
      have xΘ := θord.transitive a' a'Θ x xa
      exact (cut x xΘ).mpr ((cut' x xΘ).mp xa),fun xa => by
      have xΘ := θord.transitive a aΘ x xa
      exact (cut' x xΘ).mpr ((cut x xΘ).mp xa)⟩
    subst a'
    have eq : U = U₀ := Z.1.eq_of_same_members U U₀ fun x => ⟨fun xu =>
      (actual.2 x (test.1 x xu)).mpr ((test.2 x (test.1 x xu)).mp xu),fun xu =>
      (test.2 x (actual.1 x xu)).mpr ((actual.2 x (actual.1 x xu)).mp xu)⟩
    exact eq.symm ▸ iu
  · intro i U iD iu
    obtain_dep ⟨iα,t,h⟩ := (ds i).mp iD
    exact owned i t U iα h iu

end YesMetaZFC.SetTheory.Pmax
