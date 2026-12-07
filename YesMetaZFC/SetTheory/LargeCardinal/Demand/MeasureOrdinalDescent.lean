import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureTowerQuotientTable

/-! # 实际序数商中的相邻下降判定 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_label_value_d / rq_label_value_m (J n f a) in M :=
  ⟪∃ c X G δ q, rd_entry0_sat_l(n,c,J) ∧ Rd_quad_d(c,X,G,δ,q) ∧ rd_entry0_sat_l(f,a,q)⟫

set_predicate Rq_label_step_d / rq_label_step_m (θ J n m a b) in M :=
  ⟪∃ c d X Y G H δ γ q r t z,
    rd_entry0_sat_l(n,c,J) ∧ rd_entry0_sat_l(m,d,J) ∧ Rd_quad_d(c,X,G,δ,q) ∧ Rd_quad_d(d,Y,H,γ,r) ∧
    Fn0_d(Y,X,t) ∧
    (∀ v w, rd_entry0_sat_l(v,w,t) ↔ v ∈ Y ∧ w ∈ X ∧ w ⊆ v) ∧
    Rq_lift_value_d(Y,X,θ,t,q,r,a,z) ∧ b ∈ z⟫

/-- 在固定实际商表中，下降证据是同一张给各维选序数的实际图。 -/
structure Rq_label_descent_d (ω θ J S A : M.Domain) : Prop where
  function : Fn0_d ω S A
  labels : ∀ n a, Rd_entry_d n a A → ∃ c X G δ q, Rd_entry_d n c J ∧ Rd_quad_d c X G δ q ∧ M.mem a δ
  step : ∀ n m a b, M.SuccessorOf m n → Rd_entry_d n a A → Rd_entry_d m b A →
    Rq_label_step_d θ J n m a b

include Z in
theorem rq_label_value_l {ω C J n c X G δ q f a : M.Domain}
    (table : Fn0_d ω C J) (nc : Rd_entry_d n c J) (code : Rd_quad_d c X G δ q) :
    Rq_label_value_d J n f a ↔ Rd_entry_d f a q := by
  refine ⟨?_,fun fa => ⟨c,X,G,δ,q,nc,code,fa⟩⟩
  rintro ⟨d,Y,H,γ,r,nd,code',fa⟩
  have eq := (fn0_function_l (ZF.modelsKP Z) table).1.2 n d c nd nc
  subst d
  exact (code'.unique_l code).2.2.2 ▸ fa

private theorem rq_drop_point_l {n P θ X Y t f g f' v : M.Domain}
    (xx : Rq_words_d n P X) (vy : M.mem v Y)
    (ft : Fn0_d Y X t) (law : ∀ v u, Rd_entry_d v u t ↔ M.mem v Y ∧ M.mem u X ∧ M.MemberSubset u v)
    (ff : Fn0_d X θ f) (comp : Cp0_d Y X θ t f f') :
    Rq_drop_at_d n P θ f g v ↔ Rq_point_d θ g f' v := by
  constructor
  · rintro ⟨u,fu,uv,a,aθ,b,bθ,ua,vb,ba⟩
    have vu := (law v u).mpr ⟨vy,(xx u).mpr fu,uv⟩
    exact_pack ⟨b,bθ,a,aθ,vb,(comp.value_l ft ff vu).mpr ua,ba⟩
  · rintro ⟨b,bθ,a,aθ,vb,va,ba⟩
    obtain_dep ⟨u,ux,vu⟩ := ft.2.1 v vy
    exact_pack ⟨u,(xx u).mp ux,((law v u).mp vu).2.2,a,aθ,b,bθ,
      (comp.value_l ft ff vu).mp va,vb,ba⟩

include Z in
theorem rq_label_step_at_l {θ U_t C L U V X Y A B δ γ q r c d t a b : M.Domain}
    (fn : Fn0_d U_t C L) (uc : Rd_entry_d U c L) (vd : Rd_entry_d V d L)
    (cc : Rd_quad_d c X A δ q) (dd : Rd_quad_d d Y B γ r) (ft : Fn0_d Y X t)
    (law : ∀ v u, Rd_entry_d v u t ↔ M.mem v Y ∧ M.mem u X ∧ M.MemberSubset u v) :
    Rq_label_step_d θ L U V a b ↔ ∃ z, Rq_lift_value_d Y X θ t q r a z ∧ M.mem b z := by
  let kp := ZF.modelsKP Z
  refine ⟨?_,fun ⟨z,lift,lt⟩ => ⟨c,d,X,Y,A,B,δ,γ,q,r,t,z,uc,vd,cc,dd,ft,law,lift,lt⟩⟩
  rintro ⟨c',d',X',Y',A',B',δ',γ',q',r',t',z,uc',vd',cc',dd',ft',law',lift,lt⟩
  have ec := (fn0_function_l kp fn).1.2 U c' c uc' uc
  have ed := (fn0_function_l kp fn).1.2 V d' d vd' vd
  subst c' d'
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := cc.unique_l cc'
  obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := dd.unique_l dd'
  have eq := (fn0_function_l kp ft').1.1.eq_of_pairMember_iff Z.1 (fn0_function_l kp ft).1.1
    (fun v u => (law' v u).trans (law v u).symm)
  subst t'
  exact ⟨z,lift,lt⟩

/-- 规范商可以按任意索引读取。有限候选和整塔共用同一条逐点下降判据。 -/
theorem rq_chart_step_l {P θ N D C J i j n m U V X Y G H δ γ q r c d f g a b : M.Domain}
    (coh : Td_coherent_tower_d P N) (table : Fn0_d D C J)
    (ic : Rd_entry_d i c J) (jd : Rd_entry_d j d J)
    (code : Rd_quad_d c X G δ q) (code' : Rd_quad_d d Y H γ r)
    (nU : Rd_entry_d n U N) (mV : Rd_entry_d m V N)
    (xx : Rq_words_d n P X) (yy : Rq_words_d m P Y)
    (uu : FilterZF.IsFilter_d (ℳ := M) X U) (vv : FilterZF.IsFilter_d (ℳ := M) Y V)
    (h : Rq_ordinal_quotient_d Z X θ U G δ q) (k : Rq_ordinal_quotient_d Z Y θ V H γ r)
    (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b r) (nm : M.MemberSubset n m) :
    Rq_label_step_d θ J i j a b ↔ ∃ B, M.mem B V ∧ ∀ v, M.mem v B → Rq_drop_at_d n P θ f g v := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨t,_,ft,law,ji,graph,_⟩ := coh.ordinal_prefix_l Z nU mV nm
    ((rq_words_l Z).mp xx) ((rq_words_l Z).mp yy) uu vv h k
  have ff := fn0_of_function_l kp ((h.space f).mp (h.function.input_mem_of_pairMember fa))
  obtain_dep ⟨f',cf⟩ := cp0_exists_l kp ft ff
  obtain_dep ⟨z,_,fz⟩ := k.function.2.2 f' ((k.space f').mpr (fn0_function_l kp cf.1))
  have lift : Rq_lift_value_d Y X θ t q r a z := ⟨f,f',fa,fz,cf⟩
  have az := (graph a z).mpr lift
  have rank : Rq_label_step_d θ J i j a b ↔ M.mem b z :=
    (rq_label_step_at_l Z table ic jd code code' ft law).trans
      ⟨fun ⟨w,aw,bw⟩ => ji.1.1.2 a w z ((graph a w).mpr aw) az ▸ bw,
        fun bz => ⟨z,lift,bz⟩⟩
  exact rank.trans ((k.read g f' b z gb fz).2.trans (exists_congr fun B =>
    and_congr_right fun bV => forall_congr' fun v => imp_congr_right fun vB =>
      (rq_drop_point_l xx (vv.1 B bV v vB) ft law ff cf).symm))

/-- 原整塔按自然数维数编号时的相邻下降判据。 -/
theorem rq_label_step_l {ω P θ U_t N C J n m U V X Y G H δ γ q r c d f g a b : M.Domain}
    (tower : Rq_measure_tower_d ω P U_t N) (table : Fn0_d ω C J)
    (nc : Rd_entry_d n c J) (md : Rd_entry_d m d J)
    (code : Rd_quad_d c X G δ q) (code' : Rd_quad_d d Y H γ r)
    (nU : Rd_entry_d n U N) (mV : Rd_entry_d m V N)
    (xx : Rq_words_d n P X) (yy : Rq_words_d m P Y)
    (h : Rq_ordinal_quotient_d Z X θ U G δ q) (k : Rq_ordinal_quotient_d Z Y θ V H γ r)
    (fa : Rd_entry_d f a q) (gb : Rd_entry_d g b r) (suc : M.SuccessorOf m n) :
    Rq_label_step_d θ J n m a b ↔ ∃ B, M.mem B V ∧ ∀ v, M.mem v B → Rq_drop_at_d n P θ f g v :=
  rq_chart_step_l Z tower.coherent table nc md code code' nU mV xx yy
    (tower.filter_l Z nU xx).1 (tower.filter_l Z mV yy).1 h k fa gb (fun i hi => (suc i).mpr (.inl hi))

theorem Rq_tower_quotients_d.at_l {ω P θ N C J n : M.Domain}
    (table : Rq_tower_quotients_d ω P θ N C J) (nw : M.mem n ω) :
    ∃ c U X G δ q, Rd_entry_d n c J ∧ Rd_entry_d n U N ∧ Rd_quad_d c X G δ q ∧
      Rq_words_d n P X ∧ Rq_ordinal_quotient_d Z X θ U G δ q := by
  obtain_dep ⟨c,_,nc⟩ := table.function.2.1 n nw
  obtain_dep ⟨U,X,G,δ,q,nU,code,xx,h⟩ := table.row n c nc
  exact_pack ⟨c,U,X,G,δ,q,nc,nU,code,xx,(rq_ordinal_spec_l Z).mp h⟩

private set_predicate Rq_rep_label_row_d / rq_rep_label_row_m (J F n a) in M :=
  ⟪∃ f, rd_entry0_sat_l(n,f,F) ∧ Rq_label_value_d(J,n,f,a)⟫

private set_predicate Rq_label_rep_row_d / rq_label_rep_row_m (J A n f) in M :=
  ⟪∃ a, rd_entry0_sat_l(n,a,A) ∧ Rq_label_value_d(J,n,f,a)⟫

include Z in
/-- 下降代表列和下降序数列可在固定的真实商表中双向转换。
    两次转换都收集整个内部 ω 上的实际函数图。 -/
theorem rq_desc_quotient_l (CM : M.Models ZFC)
    {ω P θ U_t N C J : M.Domain} (tower : Rq_measure_tower_d ω P U_t N)
    (table : Rq_tower_quotients_d ω P θ N C J) :
    (∃ S F, Rq_desc_reps_d ω P θ N S F) ↔ ∃ S A, Rq_label_descent_d ω θ J S A := by
  let kp := ZF.modelsKP Z
  constructor
  · rintro ⟨S,F,desc⟩
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => J),fun _ => J⟩
    let φ : BinarySchema 2 := {code := closedₛ rq_rep_label_row_m (.bound 3) (.bound 2) (.bound 1) .newest}
    have sat n a : φ.denote ρ n a ↔ Rq_rep_label_row_d J F n a := readₛ rq_rep_label_row_sat_l Z.1 ..
    obtain_dep ⟨V,A,fn,law⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
      obtain_dep ⟨c,U,X,G,δ,q,nc,nU,code,xx,h⟩ := table.at_l Z nw
      obtain_dep ⟨f,_,nf⟩ := desc.function.2.1 n nw
      obtain_dep ⟨Y,yy,ff⟩ := desc.words n f nf
      have e := Z.1.eq_of_same_members Y X fun v => (yy v).trans (xx v).symm
      have fG := (h.space f).mpr (fn0_function_l kp (e ▸ ff))
      obtain_dep ⟨a,_,fa⟩ := h.function.2.2 f fG
      exact ⟨a,(sat n a).mpr ⟨f,nf,(rq_label_value_l Z table.function nc code).mpr fa⟩⟩)
    have read {n a} (na : Rd_entry_d n a A) := (sat n a).mp (law n a na)
    refine ⟨V,A,fn0_of_function_l kp fn,?_,?_⟩
    · intro n a na
      obtain_dep ⟨c,U,X,G,δ,q,nc,nU,code,xx,h⟩ := table.at_l Z (fn.input_mem_of_pairMember na)
      obtain_dep ⟨f,nf,fa⟩ := read na
      exact_pack ⟨c,X,G,δ,q,nc,code,h.function.output_mem_of_pairMember
        ((rq_label_value_l Z table.function nc code).mp fa)⟩
    · intro n m a b suc na mb
      obtain_dep ⟨c,U,X,G,δ,q,nc,nU,code,xx,h⟩ := table.at_l Z (fn.input_mem_of_pairMember na)
      obtain_dep ⟨d,W,Y,H,γ,r,md,mW,code',yy,k⟩ := table.at_l Z (fn.input_mem_of_pairMember mb)
      obtain_dep ⟨f,nf,fa⟩ := read na
      obtain_dep ⟨g,mg,gb⟩ := read mb
      obtain_dep ⟨V,B,mV,bV,drop⟩ := desc.drop n m f g suc nf mg
      have e := (fn0_function_l kp tower.function).1.2 m V W mV mW
      exact (rq_label_step_l Z tower table.function nc md code code' nU mW xx yy h k
        ((rq_label_value_l Z table.function nc code).mp fa)
        ((rq_label_value_l Z table.function md code').mp gb) suc).mpr ⟨B,e ▸ bV,drop⟩
  · rintro ⟨S,A,desc⟩
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => J),fun _ => J⟩
    let φ : BinarySchema 2 := {code := closedₛ rq_label_rep_row_m (.bound 3) (.bound 2) (.bound 1) .newest}
    have sat n f : φ.denote ρ n f ↔ Rq_label_rep_row_d J A n f := readₛ rq_label_rep_row_sat_l Z.1 ..
    obtain_dep ⟨V,F,fn,law⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
      obtain_dep ⟨a,_,na⟩ := desc.function.2.1 n nw
      obtain_dep ⟨c,X,G,δ,q,nc,code,aδ⟩ := desc.labels n a na
      obtain_dep ⟨U,X',G',δ',q',nU,code',xx,spec⟩ := table.row n c nc
      obtain_dep ⟨ex,eg,eδ,eq⟩ := code'.unique_l code
      subst X' G' δ' q'
      have h := (rq_ordinal_spec_l Z).mp spec
      obtain_dep ⟨f,_,fa⟩ := h.onto a aδ
      exact ⟨f,(sat n f).mpr ⟨a,na,(rq_label_value_l Z table.function nc code).mpr fa⟩⟩)
    have read {n f} (nf : Rd_entry_d n f F) := (sat n f).mp (law n f nf)
    refine ⟨V,F,fn0_of_function_l kp fn,?_,?_⟩
    · intro n f nf
      obtain_dep ⟨c,U,X,G,δ,q,nc,nU,code,xx,h⟩ := table.at_l Z (fn.input_mem_of_pairMember nf)
      obtain_dep ⟨a,na,fa⟩ := read nf
      have fG := h.function.input_mem_of_pairMember ((rq_label_value_l Z table.function nc code).mp fa)
      exact ⟨X,xx,fn0_of_function_l kp ((h.space f).mp fG)⟩
    · intro n m f g suc nf mg
      obtain_dep ⟨c,U,X,G,δ,q,nc,nU,code,xx,h⟩ := table.at_l Z (fn.input_mem_of_pairMember nf)
      obtain_dep ⟨d,W,Y,H,γ,r,md,mW,code',yy,k⟩ := table.at_l Z (fn.input_mem_of_pairMember mg)
      obtain_dep ⟨a,na,fa⟩ := read nf
      obtain_dep ⟨b,mb,gb⟩ := read mg
      obtain_dep ⟨B,bW,point⟩ := (rq_label_step_l Z tower table.function nc md code code' nU mW xx yy h k
        ((rq_label_value_l Z table.function nc code).mp fa)
        ((rq_label_value_l Z table.function md code').mp gb) suc).mp (desc.step n m a b suc na mb)
      exact ⟨W,B,mW,bW,point⟩

/-- 预先固定的序数界支持任意实际塔。整塔不完备当且仅当其真实规范序数商
    存在一张沿相邻投影严格下降的实际序数列。 -/
theorem rq_bad_tower_ordinals_l (CM : M.Models ZFC) {ω P H θ U_t N : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω P H) (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual I θ H) (tower : Rq_measure_tower_d ω P U_t N) :
    ∃ C J, Rq_tower_quotients_d ω P θ N C J ∧
      ((¬ Rq_thread_complete_d ω P N) ↔ ∃ S A, Rq_label_descent_d ω θ J S A) := by
  have ne : ∃ z, M.mem z θ := by
    apply Classical.byContradiction
    intro no
    exact size (ZF.exists_inclusionInjection Z I (fun z hz => (no ⟨z,hz⟩).elim))
  obtain_dep ⟨C,J,table⟩ := rq_tower_quotients_l Z CM hw oθ ne tower
  exact ⟨C,J,table,(rq_bad_tower_reps_l Z CM hw space oθ size tower).trans
    (rq_desc_quotient_l Z CM tower table)⟩

end YesMetaZFC.SetTheory.LargeCardinal
