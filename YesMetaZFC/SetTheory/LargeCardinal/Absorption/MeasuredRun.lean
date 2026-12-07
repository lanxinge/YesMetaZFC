import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRange

/-! # 已选吸收枝的高层返回像实现 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 高层行同时记录原低层返回图的精确限制、秩段的像和测度参数的像。 -/
set_predicate Nm_high_row_d / nm_high_row_m (ω e U V F κ μ i A) in M using Z,I,Z.1 :=
  ⟪∃ h Y c P R τ k u, esp_entry(i,h,F) ∧ esp_domain(Y,h) ∧
    Smem_d(c,P,R) ∧ Formula.satisfies_isTransitive_iff(P) ∧ smap_sat_l(ω,c,e,P,U,τ) ∧
    Formula.satisfies_isRange_iff(A,τ) ∧ esp_entry(k,κ,τ) ∧ esp_entry(u,μ,τ) ∧
    esp_entry(Y,V,τ) ∧ Formula.satisfies_isRestriction_iff(h,τ,Y)⟫

/-- 旧返回像沿同一树序包含于新返回像。 -/
set_predicate Nm_range_order_d / nm_range_order_m (T H i A) in M :=
  ⟪∀ m D, esp_entry(m,i,T) → esp_entry(m,D,H) → D ⊆ A⟫

/-- 沿满射的节点图读回每一点，所以共用原返回图的两个规范腿字面相等。 -/
private theorem nm_leg_unique_l {X Y s f g h : M.Domain}
    (bij : M.IsSetBijectionFromTo I s X Y) (fg : M.IsSetRelation I f) (gg : M.IsSetRelation I g)
    (fb : ∀ x y, Rd_entry_d x y f → M.mem x Y) (gb : ∀ x y, Rd_entry_d x y g → M.mem x Y)
    (fcomp : It_comp_d s f h) (gcomp : It_comp_d s g h) : f = g := by
  have move {f g} (fb : ∀ x y, Rd_entry_d x y f → M.mem x Y)
      (fcomp : It_comp_d s f h) (gcomp : It_comp_d s g h) x y (xy : Rd_entry_d x y f) : Rd_entry_d x y g := by
    obtain_dep ⟨a,_,ax⟩ := bij.2 x (fb x y xy)
    obtain_dep ⟨b,ab,by₀⟩ := (gcomp.2 a y).mp ((fcomp.2 a y).mpr ⟨x,ax,xy⟩)
    exact bij.1.1.1.2 a b x ab ax ▸ by₀
  exact fg.eq_of_pairMember_iff Z.1 gg (fun x y => ⟨move fb fcomp gcomp x y,move gb gcomp fcomp x y⟩)

variable (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "J" => kp_pair_l (ZF.modelsKP Z₀)

/-- 在原树已经选出的返回枝上，内部自然数递归的每一个高层返回像均有
实际传递实现。活动步直接施加同一扩展器，填充步保持原高层实现。 -/
theorem nm_branch_ranges_l
    {ω a X R o T Q G E B d N W P v V W₀ η j π
      e U S₀ α l X₀ R₀ τ κ μ C : M.Domain}
    (tree : It_tree_d Z₀ ω a ω T Q G E) (root : Zc_model_d J ω a X R)
    (mx : Smem_d J a X R) (xt : M.TransitiveSet X) (ho : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d J ω B Q G d N W P)
    (mv : Smem_d J v V W₀) (vt : M.TransitiveSet V) (ret : Smap_d J ω d v N V η)
    (oj : Rd_entry_d o j P) (square : It_comp_d j η π)
    (cf : M.IsSetFunction J C) (cd : M.IsDomainOf J ω C)
    (table : ∀ i f c X R, Rd_entry_d i f C → Rd_entry_d i c Q → Smdl_d J c X R →
      ∃ Y e S, Wc_iso_d X R Y f ∧ Smem_d J e Y S ∧ Smap_d J ω c e X Y f)
    (mt : Smem_d J e U S₀) (rankU : V_d J α U) (regU : M.IsRegularCardinal J α)
    (regκ : M.IsRegularCardinal J κ)
    (mp : Smem_d J l X₀ R₀) (pt : M.TransitiveSet X₀) (top : Smap_d J ω l e X₀ U τ)
    (k u : (smdl_structure_l J (R := R₀) mp.1.2.1).Domain)
    (measure : Nm_measure_d k u) (kκ : Rd_entry_d k.val κ τ) (uμ : Rd_entry_d u.val μ τ)
    (xV : Rd_entry_d X V τ) (rank : Vr_d X₀ k.val X) (cut : M.IsRestrictionOf J π τ X) :
    ∃ F H, M.IsSetFunction J F ∧ M.IsDomainOf J B F ∧
      (∀ i h, Rd_entry_d i h F ↔ M.mem i B ∧ Nm_branch_leg_d C P η i h) ∧
      (∀ i h s r c A R, Rd_entry_d i h F → Rd_entry_d i s C → Rd_entry_d i r P →
        Rd_entry_d i c Q → Smdl_d J c A R →
        ∃ Y b W, Wc_iso_d A R Y s ∧ Smem_d J b Y W ∧ Smap_d J ω c b A Y s ∧
          Smap_d J ω b v Y V h ∧
          ∃ g, Smap_d J ω c v A V g ∧ It_comp_d r η g ∧ It_comp_d s h g) ∧
      M.IsSequenceOfLength J H ω ∧
      (∀ A, Rd_entry_d o A H → M.IsRangeOf J A τ) ∧
      (∀ i A, Rd_entry_d i A H → ¬ M.mem i B → A = U) ∧
      ∀ i, M.mem i B → ∀ A, Rd_entry_d i A H →
        Nm_high_row_d Z₀ ω e U V F κ μ i A ∧ Nm_range_order_d T H i A := by
  let kp := ZF.modelsKP Z₀
  have hw := tree.omega
  have ut := v_transitive_l J rankU
  have order := tree.diagram.order
  have a₀ := tree.root o ho
  have hX₀ := top.1.1.input_mem_of_pairMember xV
  obtain_dep ⟨_,eid,_⟩ := smap_identity_l J Z₀ (X := X) (c := a) hw
  obtain ⟨_,owner₀⟩ := (tree.sources o a a₀).image_mem_l Z₀ mx.1 mx xt eid
  have wP := pt X hX₀ ω owner₀.omega_mem
  have wU := top.1.1.output_mem_of_pairMember (top.omega_l J Z₀ hw pt ut mp mt wP)
  obtain_dep ⟨_,S,full⟩ := ic_regular_model_l hZFC hw
    (ZF.v_ordinal_height_l Z₀ rankU (hw.isOrdinal kp) wU) regU rankU
  obtain_dep ⟨_,mt'⟩ := full.source.code
  obtain_dep ⟨_,eS⟩ := smem_unique_l J Z₀.1 mt' mt
  subst S
  have vRank := (top.hierarchy_l Z₀ hw pt ut mp mt kκ xV).mp rank
  let K : (smdl_structure_l J (R := S₀) mt.1.2.1).Domain := ⟨κ,top.1.1.output_mem_of_pairMember kκ⟩
  let M₀ : (smdl_structure_l J (R := S₀) mt.1.2.1).Domain := ⟨μ,top.1.1.output_mem_of_pairMember uμ⟩
  have targetMeasure : Nm_measure_d K M₀ :=
    (nm_measure_map_l Z₀ hw pt ut mp mt top (k' := K) (u' := M₀) kκ uμ).mp measure
  obtain_dep ⟨F,ff,fd,fs,rows⟩ := cone.collapse_returns_l Z₀ hw tree.diagram branch.subset ret cf cd table
  obtain ⟨H₀,h₀⟩ := ZF.exists_range_of_setFunction Z₀ J top.1.1.1 top.1.1.2.1
  obtain_dep ⟨H,hH,steps⟩ := nm_range_table_l Z₀ (B := B) (T := T) (E := E) (C := C) (F := F) (U := U) (H₀ := H₀) hw
  have bo := (cone.domain o).mpr ⟨j,oj⟩
  have rootImage A (oa : Rd_entry_d o A H) : A = H₀ := by
    obtain_dep ⟨_,_,read⟩ := steps o A oa
    apply Z₀.1.eq_of_same_members
    intro y
    refine (read y).trans ⟨?_,?_⟩
    · rintro ⟨_,h⟩
      rcases h with ⟨_,_,m,_,_,_,pred,_⟩ | (no | ⟨_,hy⟩)
      · exact (ho m pred.1).elim
      · exact (no bo).elim
      · exact hy
    · intro hy
      obtain_dep ⟨x,xy⟩ := (h₀ y).mp hy
      exact ⟨top.1.1.output_mem_of_pairMember xy,Or.inr (Or.inr ⟨ho,hy⟩)⟩
  refine_pack ⟨F,H,ff,fd,fs,rows,hH,fun A oa => (rootImage A oa).symm ▸ h₀,?_,?_⟩
  · intro i A ia outside
    obtain_dep ⟨_,_,spec⟩ := steps i A ia
    exact Z₀.1.eq_of_same_members A U (fun y => (spec y).trans
      ⟨And.left,fun hy => ⟨hy,Or.inr (Or.inl outside)⟩⟩)
  let ρ : Env M 10 := ⟨fun i => [B,H,ω,e,U,V,F,κ,μ,T].get i,fun _ => ω⟩
  let φ : UnarySchema 10 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
        (.conj (nm_high_row_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
          (.bound 9) (.bound 10) (.bound 1) .newest) (nm_range_order_m (.bound 11) (.bound 3) (.bound 1) .newest)))) }
  have sat i : φ.denote ρ i ↔ M.mem i B → ∀ A, Rd_entry_d i A H →
      Nm_high_row_d Z₀ ω e U V F κ μ i A ∧ Nm_range_order_d T H i A := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_conj_iff,rd_entry0_sat_l Z₀.1,nm_high_row_sat_l Z₀,nm_range_order_sat_l Z₀.1]
    rfl
  intro i
  apply (sat i).mp (ZF.mem_ind_l M Z₀ J φ ρ ?_ i)
  intro i ih
  apply (sat i).mpr
  intro bi D iD
  have iw := branch.subset i bi
  obtain_dep ⟨q,iq⟩ := (fd i).mp bi
  obtain ⟨n,in₀⟩ := (cone.domain i).mp bi
  obtain_dep ⟨s,is⟩ := (cd i).mp iw
  obtain_dep ⟨L,rest,read⟩ := steps i D iD
  rcases omega_cases_eq_l kp hw ho iw with oi | ⟨ξ,_,succ⟩
  · subst i
    have nj := cone.function.2 o n j in₀ oj
    subst n
    obtain_dep ⟨Y,b,S,iso,my,es,eq₀,g,eg,jg,qg⟩ := rows o q s j a X R iq is oj a₀ mx.1
    obtain_dep ⟨id,fi,ids⟩ := fn0_identity_l kp X
    have wid : Wc_iso_d X R X id := ⟨xt,fi,fun x hx => ⟨x,hx,(ids x x).mpr ⟨hx,rfl⟩⟩,
      fun x _ y _ z _ xz yz => ((ids x z).mp xz).2.trans ((ids y z).mp yz).2.symm,
      fun x hx y hy z _ w _ xz yw => by
        obtain rfl := ((ids x z).mp xz).2
        obtain rfl := ((ids y w).mp yw).2
        exact (mx.2 x y).trans ((and_iff_right hx).trans ((and_iff_right hy).trans Iff.rfl))⟩
    have yx := iso.unique_l Z₀ wid
    have sid := iso.graph_unique_l Z₀ wid
    subst Y s
    have eq := jg.unique_l Z₀.1 square
    subst g
    have qr x y : Rd_entry_d x y q ↔ Rd_entry_d x y π :=
      ((qg.2 x y).trans
        ⟨fun ⟨z,xz,zy⟩ => ((ids x z).mp xz).2.symm ▸ zy,fun xy =>
          ⟨x,(ids x x).mpr ⟨eq₀.1.1.input_mem_of_pairMember xy,rfl⟩,xy⟩⟩).symm
    have qπ := eq₀.1.1.1.1.eq_of_pairMember_iff Z₀.1 eg.1.1.1.1 qr
    subst q
    have D₀ := rootImage D iD
    subst D
    refine ⟨⟨π,X,l,X₀,R₀,τ,k.val,u.val,iq,eq₀.1.1.2.1,mp,pt,top,h₀,kκ,uμ,xV,cut⟩,?_⟩
    intro m A edge ma y hy
    rcases order.forward m o edge with eq | mo
    · subst m
      exact hH.2.1.2 o A H₀ ma iD ▸ hy
    · exact (ho m mo).elim
  · obtain_dep ⟨m,c,b,b',f,p,pred,oc,pc,nc,edge,ep,moves⟩ := tree.steps ξ i iw succ
    have mi := (pred.2 m).mpr (Or.inr (order.refl m ((hw.isOrdinal kp).transitive i iw m pred.1)))
    have bm := branch.down m i mi bi
    obtain_dep ⟨A,mA⟩ := (hH.2.2 m).mp (branch.subset m bm)
    obtain_dep ⟨⟨r,Y,l,P₀,R₁,τ,k,u,mr,dr,mp,pt,top,hA,kκ,uμ,yV,cut⟩,mono⟩ :=
      (sat m).mp (ih m pred.1) bm A mA
    have advance (incl : M.MemberSubset A D) : Nm_range_order_d T H i D := by
      intro v P hvi vh y hy
      rcases (pred.2 v).mp hvi with eq | vm
      · subst v
        exact hH.2.1.2 i P D vh iD ▸ hy
      · exact incl y (mono v P vm vh y hy)
    obtain_dep ⟨z,mz⟩ := (cone.domain m).mp bm
    obtain ⟨t,mt₀⟩ := (cd m).mp (branch.subset m bm)
    obtain_dep ⟨Y₁,T₁,my⟩ := tree.diagram.models m b pc
    obtain_dep ⟨N₁,S₁,mn⟩ := tree.diagram.models i b' nc
    obtain_dep ⟨Y₂,b₀,W₁,cy,my',et,er,g,eg,zg,tg⟩ := rows m r t z b Y₁ T₁ mr mt₀ mz pc my
    obtain_dep ⟨N₂,b₁,W₂,cn,mn',es,eq,g',eg',ng',sg'⟩ := rows i q s n b' N₁ S₁ iq is in₀ nc mn
    have eY := dr.eq Z₀.1 er.1.1.2.1
    subst Y₂
    have zn := cone.toIt_embedding_d.comp_l Z₀ tree.diagram branch.subset edge mz in₀
    have fg : It_comp_d f g' g := by
      refine ⟨zg.1,fun x y => (zg.2 x y).trans ⟨?_,?_⟩⟩
      · rintro ⟨a,xa,ay⟩
        obtain_dep ⟨w,xw,wa⟩ := (zn.2 x a).mp xa
        exact ⟨w,xw,(ng'.2 w y).mpr ⟨a,wa,ay⟩⟩
      · rintro ⟨w,xw,wy⟩
        obtain_dep ⟨a,wa,ay⟩ := (ng'.2 w y).mp wy
        exact ⟨a,(zn.2 x a).mpr ⟨w,xw,wa⟩,ay⟩
    have mL := (rest.2 m A).mpr ⟨pred.1,mA⟩
    have lf : M.IsSetFunction J L := ⟨rest.1,fun x a b xa xb =>
      hH.2.1.2 x a b ((rest.2 x a).mp xa).2 ((rest.2 x b).mp xb).2⟩
    have readStep y := (read y).trans (and_congr_right fun _ =>
      nm_branch_value_step_l Z₀ order iw bi succ pred tree.move_function lf ep mL)
    rcases moves with ⟨empty,em,eb,identity⟩ | active
    · subst m b'
      have eb := tree.diagram.model_function.2 ξ b c pc oc
      subst b
      obtain ⟨en,es₀⟩ := smdl_unique_l J mn my
      subst N₁ S₁
      have en := cn.unique_l Z₀ cy
      have st := cn.graph_unique_l Z₀ cy
      subst N₂ s
      have fm := tree.diagram.elementary ξ i f c Y₁ T₁ c Y₁ T₁ edge pc nc my mn
      have gg : g = g' := eg.1.1.1.1.eq_of_pairMember_iff Z₀.1 eg'.1.1.1.1
        (fun x y => (fg.2 x y).trans ⟨fun ⟨z,xz,zy⟩ => (identity x z xz).symm ▸ zy,fun xy => by
          obtain_dep ⟨z,_,xz⟩ := fm.1.1.2.2 x (eg'.1.1.input_mem_of_pairMember xy)
          exact ⟨z,xz,identity x z xz ▸ xy⟩⟩)
      subst g'
      have rq := nm_leg_unique_l Z₀ (cy.bijection_l kp) er.1.1.1.1 eq.1.1.1.1
        (fun _ _ => er.1.1.input_mem_of_pairMember) (fun _ _ => eq.1.1.input_mem_of_pairMember) tg sg'
      subst q
      have da : D = A := Z₀.1.eq_of_same_members D A (fun y => (readStep y).trans
        ⟨fun ⟨_,h⟩ => h.elim And.right (fun h => by
          obtain_dep ⟨_,_,_,_,_,_,_,_,_,⟨_,hp,_⟩,_⟩ := h
          obtain_dep ⟨s,_,_,_,hp⟩ := hp
          exact (empty s ((hp s).mpr (Or.inl rfl))).elim),
          fun hy => by
            obtain_dep ⟨x,xy⟩ := (hA y).mp hy
            exact ⟨top.1.1.output_mem_of_pairMember xy,Or.inl ⟨empty,hy⟩⟩⟩)
      subst D
      exact ⟨⟨r,Y,l,P₀,R₁,τ,k,u,iq,dr,mp,pt,top,hA,kκ,uμ,yV,cut⟩,advance (fun _ h => h)⟩
    · obtain ⟨s₀,xs⟩ := (cd ξ).mp ((tree.diagram.model_domain ξ).mpr ⟨c,oc⟩)
      obtain_dep ⟨X₁,R₂,mx₁⟩ := tree.diagram.models ξ c oc
      obtain_dep ⟨X₂,c',R₃,cx,mx',ex⟩ := table ξ s₀ c X₁ R₂ xs oc mx₁
      obtain ⟨j₀,hj₀⟩ := tree.diagram.map_l Z₀ (order.root_l Z₀ ho ξ ((tree.diagram.model_domain ξ).mpr ⟨c,oc⟩))
      have zj := tree.diagram.elementary o ξ j₀ a X R c X₁ R₂ hj₀ a₀ oc mx.1 mx₁
      have owner := root.map_l Z₀ hw mx₁ zj
      have power := (owner.map_l Z₀ hw mx'.1 ex).power_l Z₀ hw cx.transitive mx'
      let k₁ : (smdl_structure_l J (R := R₁) mp.1.2.1).Domain := ⟨k,top.1.1.input_mem_of_pairMember kκ⟩
      let u₁ : (smdl_structure_l J (R := R₁) mp.1.2.1).Domain := ⟨u,top.1.1.input_mem_of_pairMember uμ⟩
      have hm := (nm_measure_map_l Z₀ hw pt ut mp mt top (k := k₁) (u := u₁)
        (k' := K) (u' := M₀) kκ uμ).mpr targetMeasure
      have vr := (top.hierarchy_l Z₀ hw pt ut mp mt kκ yV).mpr vRank
      obtain_dep ⟨κ₁,L₁,f₁,κ₂,L₂,f₂,j₂,p₂,h,pay,kk,ll,ff₀,_,_,ky,⟨_,high⟩,eh,back,_,l₂,P₂,R₂',j₃,τ₂,
        model,trans,up,rt,comm,own,lowcut,cut',Nv,_,image,k₂,u₂,_,_,krt,urt,_,_⟩ :=
        active.measured_collapse_l hZFC (tree.sources ξ c oc) (tree.sources m b pc) mx₁ my mn mx' my' mn'
          cx cy cn ex et es (ZF.modelsKP (ZFC.models_zf_l (owner.native_l J Z₀ hw))) power mv vt eg' er
          fg tg mp pt k₁ u₁ hm (top.1.1.input_mem_of_pairMember yV) vr mt rankU regU top kκ uμ regκ cut yV
      have hq := nm_leg_unique_l Z₀ (cn.bijection_l kp) eh.1.1.1.1 eq.1.1.1.1
        (fun _ _ => eh.1.1.input_mem_of_pairMember) (fun _ _ => eq.1.1.input_mem_of_pairMember) back sg'
      subst h
      obtain_dep ⟨K₁,_,κK⟩ := er.1.1.2.2 κ₂ ky
      have kk' := ((cut.2 κ₂ K₁).mp κK).2
      have values y := nm_active_value_read_l Z₀ (ω := ω) (U := U) (A := A)
        cf ex.1.1.1 ff er.1.1.1 pay xs kk ll mr κK iq (y := y)
      have seeded := nm_seed_image_target_l Z₀ high full.source mp mt top kk' hA (η := q) (L := L₂)
      have out : M.IsRangeOf J D τ₂ := by
        intro y
        refine (readStep y).trans ⟨?_,?_⟩
        · rintro ⟨_,h⟩
          have v := h.elim (fun ⟨empty,_⟩ => by
            obtain_dep ⟨_,hp,_⟩ := pay
            obtain_dep ⟨s,_,_,_,hs⟩ := hp
            exact (empty s ((hs s).mpr (Or.inl rfl))).elim) (values y).mp
          exact (image y).mpr ((seeded y).mpr v)
        · rintro ⟨x,xy⟩
          exact ⟨rt.1.1.output_mem_of_pairMember xy,
            Or.inr ((values y).mpr ((seeded y).mp ((image y).mp ⟨x,xy⟩)))⟩
      have incl y (hy : M.mem y A) : M.mem y D := by
        obtain_dep ⟨x,xy⟩ := (hA y).mp hy
        obtain_dep ⟨z,_,zy⟩ := (comm.2 x y).mp xy
        exact (out y).mpr ⟨z,zy⟩
      exact ⟨⟨q,N₂,l₂,P₂,R₂',τ₂,k₂.val,u₂.val,iq,eq.1.1.2.1,model,trans,rt,out,krt,urt,Nv,cut'⟩,advance incl⟩

end YesMetaZFC.SetTheory.LargeCardinal
