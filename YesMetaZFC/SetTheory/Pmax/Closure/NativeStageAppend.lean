import YesMetaZFC.SetTheory.Pmax.Closure.NativeSuccessorLegs

/-! # 实际同时运行的统一追加与前段保留 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 将实际行表和全部入腿接入任意原阶段运行，保存全部旧字段。 -/
theorem cl_native_run_append_l {ω Ω z E α T Qs Gs H As L P β b F' N' J' V C D B₀ : M.Domain}
    (hw : M.IsOmega ω) (codes : Scode_d I ω B₀) (uniform : Sc_uniform_schema_d M ω)
    (run : Cl_stage_run_native_d K ω Ω z E α T Qs Gs H As L P)
    (next : Cl_countable_rows_native_d K ω z β b E F' N' J' V)
    (βΩ : M.mem β Ω) (higher : ∀ t δ, Rd_entry_d t δ H → M.mem δ β)
    (incoming : Cl_native_incoming_d K ω α Qs Gs H As β b N' C D) :
    ∃ η U Qs' Gs' H' As' L' P' p, M.SuccessorOf η α ∧
      Cl_stage_run_native_d K ω Ω z E η U Qs' Gs' H' As' L' P' ∧
      Cl_stage_prefix_d α T Qs Gs H As L U Qs' Gs' H' As' L' ∧
      (∀ t f, M.mem t α → (It_map_d L' t α f ↔ Rd_entry_d t f D)) ∧
      Cl_stage_package_d K ω z E Qs' H' As' α (fun k : Fin 6 => [β,b,F',N',J',V].get k) ∧
      Rt_tuple_d (fun k : Fin 6 => [β,b,F',N',J',V].get k) p := by
  obtain_dep ⟨qf,qd,gf,gd,af₀,ad₀,diag,⟨pf,pd,packs⟩,common,carrier,mv,fx,pr,lin,hf,hd,lf,ld,diagonal,small,strict⟩ := run
  obtain_dep ⟨_,_,_,nd',_,jd',_,link,un⟩ := next.1
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Q,oq⟩ := (qd o).mp ow
  obtain_dep ⟨G,og⟩ := (gd o).mp ow
  have ord := (diag o Q G oq og).order
  have no := KP.mem_irrefl_d K α
  obtain ⟨η,hη⟩ := KP.exists_successor K α
  have oη := KP.successor_isOrdinal K ord.ordinal hη
  have index t : M.mem t η ↔ M.mem t α ∨ t = α :=
    (hη t).trans (or_congr Iff.rfl ⟨K.1.eq_of_same_members t α,fun e => e ▸ fun _ => Iff.rfl⟩)
  obtain_dep ⟨U,order,ur,_⟩ := it_linear_order_l K oη
  have us t s : Rd_entry_d t s U ↔ Rd_entry_d t s T ∨ s = α ∧ (t = α ∨ M.mem t α) := by
    constructor
    · intro ts
      obtain_dep ⟨ht,hs,rel⟩ := (ur t s).mp ts
      rcases (index s).mp hs with hs | rfl
      · exact .inl (rel.elim (fun e => e.symm ▸ ord.refl s hs) (lin t s hs))
      · exact .inr ⟨rfl,((index t).mp ht).elim Or.inr Or.inl⟩
    · rintro (ts | ⟨eq,ht⟩)
      · have b := ord.bound t s ts
        exact (ur t s).mpr ⟨(index t).mpr (.inl b.1),(index s).mpr (.inl b.2),ord.forward t s ts⟩
      · subst s
        exact (ur t α).mpr ⟨(index t).mpr (ht.elim Or.inr Or.inl),hη.predecessor_mem,ht⟩
  obtain_dep ⟨A,B,af,bf,cols⟩ := cl_append_column_tables_kp_l K codes uniform qd gd diag hη order us nd'
    incoming.columns incoming.fans
  have keep {t : M.Domain} (ht : M.mem t α) {P Q R : Prop} (h : P ↔ Q ∨ t = α ∧ R) : P ↔ Q :=
    h.trans ⟨fun a => a.elim id (fun h => (no (h.1 ▸ ht)).elim),Or.inl⟩
  have bound {t s f L₀ U₀ : M.Domain} {η₀ : M.Domain} (ord : It_order_d η₀ U₀)
      (dom : M.IsDomainOf I U₀ L₀) (edge : It_map_d L₀ t s f) : M.mem t η₀ ∧ M.mem s η₀ := by
    obtain_dep ⟨p,tag,pf⟩ := edge
    exact ord.bound t s ⟨p,tag,(dom p).mpr ⟨f,pf⟩⟩
  obtain_dep ⟨H',hH,hr⟩ := Structure.IsSequenceOfLength.exists_append (value := β) K I ⟨ord.ordinal,hf,hd⟩ order.ordinal hη
  obtain_dep ⟨As',hA,ar⟩ := Structure.IsSequenceOfLength.exists_append (value := b) K I ⟨ord.ordinal,af₀,ad₀⟩ order.ordinal hη
  obtain_dep ⟨e,_,er⟩ := fn0_identity_l K V
  obtain_dep ⟨L',lf',ld',lr⟩ := it_finish_maps_kp_l K ord lf ld (fun _ h => h) incoming.common.1 incoming.common.2
    (e := e) us order.relation
  have unique {t s f g} (a : It_map_d L' t s f) (b : It_map_d L' t s g) : f = g := by
    obtain_dep ⟨p,tag,pf⟩ := a
    obtain_dep ⟨q,tag',qg⟩ := b
    exact lf'.2 p f g pf (kpair_unique_l M K.1 tag' tag ▸ qg)
  have pre : Cl_stage_prefix_d α T Qs Gs H As L U A B H' As' L' := by
    refine ⟨fun t s hs => keep hs (us t s),fun t k ht => keep ht (hr t k),
      fun t a ht => keep ht (ar t a),fun t s f hs => keep hs (lr t s f),?_⟩
    intro i Q G Q' G' iq ig iq' ig'
    obtain_dep ⟨Q₀,G₀,_,_,_,iq₀,ig₀,_,_,_,_,_,_,qr,gr,_⟩ := cols i Q' G' iq' ig'
    have eq := qf.2 i Q₀ Q iq₀ iq
    have eq' := gf.2 i G₀ G ig₀ ig
    subst Q₀ G₀
    exact ⟨fun t c ht => keep ht (qr t c),fun t s f hs => keep hs (gr t s f)⟩
  have at_new {i Q' : M.Domain} (iq' : Rd_entry_d i Q' A) : ∃ c Y R,
      Rd_entry_d i Y N' ∧ Rd_entry_d α c Q' ∧ Smem_d I c Y R := by
    obtain_dep ⟨G',ig'⟩ := (bf.2 i).mp ((af.2 i).mpr ⟨Q',iq'⟩)
    obtain_dep ⟨_,_,_,_,v,_,_,_,_,iy,sm,_,_,qr,_,_⟩ := cols i Q' G' iq' ig'
    exact_pack ⟨v 0,v 1,v 2,iy,(qr α (v 0)).mpr (.inr ⟨rfl,rfl⟩),sm⟩
  have map_entry {i Q' : M.Domain} (iq : Rd_entry_d i Q' A) {t c d X R Y S : M.Domain}
      (tc : Rd_entry_d t c Q') (td : Rd_entry_d t d Q') (sx : Smdl_d I c X R) (sy : Smem_d I d Y S) : c = d ∧ X = Y ∧ R = S := by
    obtain_dep ⟨G',ig⟩ := (bf.2 i).mp ((af.2 i).mpr ⟨Q',iq⟩)
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,dgm,_,_,_⟩ := cols i Q' G' iq ig
    have eq := dgm.model_function.2 t c d tc td
    exact ⟨eq,smdl_unique_l I (eq ▸ sx) sy.1⟩
  let w : Fin 6 → M.Domain := fun k => [β,b,F',N',J',V].get k
  obtain_dep ⟨p,tag⟩ := rt_tuple_exists_l K w
  have last : Cl_stage_package_d K ω z E A H' As' α w :=
    ⟨(hr α β).mpr (.inr ⟨rfl,rfl⟩),(ar α b).mpr (.inr ⟨rfl,rfl⟩),next,fun _ _ h => at_new h⟩
  obtain_dep ⟨P',hP,ps⟩ := Structure.IsSequenceOfLength.exists_append (value := p) K I ⟨ord.ordinal,pf,pd⟩ order.ordinal hη
  have packages : Cl_stage_packages_d K ω z E η A H' As' P' := by
    refine ⟨hP.2.1,hP.2.2,fun t r tr => ?_⟩
    rcases (ps t r).mp tr with tr | ⟨rfl,rfl⟩
    · obtain_dep ⟨v,tag,tδ,ta,table,charts⟩ := packs t r tr
      have ht := (pd t).mpr ⟨r,tr⟩
      refine_pack ⟨v,tag,(hr t _).mpr (.inl tδ),(ar t _).mpr (.inl ta),table,?_⟩
      intro i Q' iq'
      obtain_dep ⟨G',ig'⟩ := (bf.2 i).mp ((af.2 i).mpr ⟨Q',iq'⟩)
      obtain_dep ⟨Q,G,_,_,_,iq,ig,_,_,_,_,_,_,_,_,_⟩ := cols i Q' G' iq' ig'
      obtain_dep ⟨c,Y,R,iy,tc,sm⟩ := charts i Q iq
      -- 旧证书的图表沿前段的精确等价读到新序列。
      exact_pack ⟨c,Y,R,iy,((pre.columns i Q G Q' G' iq ig iq' ig').1 t c ht).mpr tc,sm⟩
    · exact ⟨w,tag,last⟩
  have rowXY {i A₀ : M.Domain} (ia : Rd_entry_d i A₀ N') : M.MemberSubset A₀ V :=
    fun x hx => (un x).mpr ⟨i,(nd' i).mpr ⟨A₀,ia⟩,A₀,ia,hx⟩
  have member {i A₀ : M.Domain} (ia : Rd_entry_d i A₀ N') : M.mem A₀ V := by
    have iw := (nd' i).mpr ⟨A₀,ia⟩
    obtain_dep ⟨l,hl,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,lW⟩ := (nd' l).mp lw
    obtain_dep ⟨J,iJ⟩ := (jd' i).mp iw
    obtain_dep ⟨J',lJ⟩ := (jd' l).mp lw
    exact rowXY lW A₀ (link i l A₀ W J J' hl.predecessor_mem ia iJ lW lJ).1
  have restrict {i Q' G' t s g : M.Domain} (iq : Rd_entry_d i Q' A) (ig : Rd_entry_d i G' B)
      (tg : It_map_d G' t s g) : ∃ f, It_map_d L' t s f ∧ ∀ c X R, Rd_entry_d t c Q' → Smdl_d I c X R →
        ∀ x y, Rd_entry_d x y g ↔ M.mem x X ∧ Rd_entry_d x y f := by
    obtain_dep ⟨Q,G,r,e₀,v,iq₀,ig₀,ir,tag,iy,sm,fan,dgm,qr,gr,es⟩ := cols i Q' G' iq ig
    rcases (gr t s g).mp tg with tg | ⟨hs,⟨ht,hg⟩ | tg₀⟩
    · have ht := (bound ord (diag i Q G iq₀ ig₀).map_domain tg).1
      obtain_dep ⟨f,tf,read⟩ := common i i Q G Q G iq₀ ig₀ iq₀ ig₀ t s g g tg tg
      exact ⟨f,(lr t s f).mpr (.inl tf),fun c X R tc sx =>
        (read c X R c X R ((keep ht (qr t c)).mp tc) ((keep ht (qr t c)).mp tc) sx sx).1⟩
    · subst t s g
      refine ⟨e,(lr _ _ e).mpr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩),fun c X R tc sx => ?_⟩
      obtain_dep ⟨_,eq,_⟩ := map_entry iq tc ((qr α (v 0)).mpr (.inr ⟨rfl,rfl⟩)) sx sm
      subst X
      exact fun x y => (es x y).trans ⟨fun ⟨hx,eq⟩ => ⟨hx,(er x y).mpr ⟨rowXY iy x hx,eq⟩⟩,
        fun ⟨hx,xy⟩ => ⟨hx,((er x y).mp xy).2⟩⟩
    · subst s
      have ht := (fan.domain t).mpr ⟨g,tg₀⟩
      obtain_dep ⟨j,tj⟩ := (incoming.common.2 t).mp ht
      refine ⟨j,(lr _ _ j).mpr (.inr ⟨rfl,.inr tj⟩),fun c X R tc sx => ?_⟩
      exact (incoming.restrict t j i Q G r (v 1) c X R v tj iq₀ ig₀ ir iy tag ((keep ht (qr t c)).mp tc) sx).2 g tg₀
  have next_carrier i Q' t s f c X R d Y S (iq : Rd_entry_d i Q' A) (tf : It_map_d L' t s f)
      (tc : Rd_entry_d t c Q') (sd : Rd_entry_d s d Q') (sx : Smdl_d I c X R) (sy : Smdl_d I d Y S) :
      Rd_entry_d X Y f := by
    obtain_dep ⟨G',ig⟩ := (bf.2 i).mp ((af.2 i).mpr ⟨Q',iq⟩)
    obtain_dep ⟨Q,G,r,_,v,iq₀,ig₀,ir,tag,ia,dst,_,_,qr,_,_⟩ := cols i Q' G' iq ig
    rcases (lr t s f).mp tf with tf | ⟨hs,⟨ht,eq⟩ | tf₀⟩
    · obtain_dep ⟨ht,hs⟩ := bound ord ld tf
      exact carrier i Q t s f c X R d Y S iq₀ tf ((keep ht (qr t c)).mp tc) ((keep hs (qr s d)).mp sd) sx sy
    · subst t s f
      have ac : Rd_entry_d α (v 0) Q' := (qr α (v 0)).mpr (.inr ⟨rfl,rfl⟩)
      obtain_dep ⟨_,ex,_⟩ := map_entry iq tc ac sx dst
      obtain_dep ⟨_,ey,_⟩ := map_entry iq sd ac sy dst
      subst X Y
      exact (er (v 1) (v 1)).mpr ⟨member ia,rfl⟩
    · subst s
      have ht := (incoming.common.2 t).mpr ⟨f,tf₀⟩
      obtain_dep ⟨_,ey,_⟩ := map_entry iq sd ((qr α (v 0)).mpr (.inr ⟨rfl,rfl⟩)) sy dst
      subst Y
      exact (incoming.restrict t f i Q G r (v 1) c X R v tf₀ iq₀ ig₀ ir ia tag ((keep ht (qr t c)).mp tc) sx).1
  have tipH {k} (hk : Rd_entry_d α k H') : k = β :=
    ((hr α k).mp hk).elim (fun h => (no ((hd α).mpr ⟨k,h⟩)).elim) And.right
  have tipA {b₀} (hb : Rd_entry_d α b₀ As') : b₀ = b :=
    ((ar α b₀).mp hb).elim (fun h => (no ((ad₀ α).mpr ⟨b₀,h⟩)).elim) And.right
  have values i G' t s g (ig : Rd_entry_d i G' B) (tg : It_map_d G' t s g) :
      (∀ k l, Rd_entry_d t k H' → Rd_entry_d s l H' → Rd_entry_d k l g) ∧
      (∀ k, Rd_entry_d t k H' → ∀ x, M.mem x k → Rd_entry_d x x g) ∧
      (∀ a b, Rd_entry_d t a As' → Rd_entry_d s b As' → Rd_entry_d a b g) := by
    obtain_dep ⟨Q',iq⟩ := (af.2 i).mp ((bf.2 i).mpr ⟨G',ig⟩)
    obtain_dep ⟨Q,G,r,e₀,v,iq₀,ig₀,ir,tag,ia,dst,fan,_,qr,gr,es⟩ := cols i Q' G' iq ig
    rcases (gr t s g).mp tg with tg | ⟨hs,⟨ht,hg⟩ | tg₀⟩
    · obtain_dep ⟨ht,hs⟩ := bound ord (diag i Q G iq₀ ig₀).map_domain tg
      exact ⟨fun k l tk sl => mv i G t s g k l ig₀ tg ((keep ht (hr t k)).mp tk) ((keep hs (hr s l)).mp sl),
        fun k tk => fx i G t s g k ig₀ tg ((keep ht (hr t k)).mp tk),
        fun a b ta sb => pr i G t s g a b ig₀ tg ((keep ht (ar t a)).mp ta) ((keep hs (ar s b)).mp sb)⟩
    · subst t s g
      obtain_dep ⟨_,_,tr,_,hβ,hb⟩ := next.root_fields_l K ia
      refine ⟨fun k l tk hl => (tipH tk).symm ▸ (tipH hl).symm ▸ (es β β).mpr ⟨hβ,rfl⟩,
        fun k tk x hx => (es x x).mpr ⟨tr β hβ x (tipH tk ▸ hx),rfl⟩,
        fun p q tp hq => (tipA tp).symm ▸ (tipA hq).symm ▸ (es b b).mpr ⟨hb,rfl⟩⟩
    · subst s
      have ht := (fan.domain t).mpr ⟨g,tg₀⟩
      obtain_dep ⟨j,tj⟩ := (incoming.common.2 t).mp ht
      obtain_dep ⟨p,tp⟩ := (pd t).mp ht
      obtain_dep ⟨w,_,tδ,ta,table,charts⟩ := packs t p tp
      obtain_dep ⟨c,Y,R,iy,tc,src⟩ := charts i Q iq₀
      obtain_dep ⟨_,_,tr,_,hδ,ha⟩ := Cl_countable_rows_native_d.root_fields_l K table iy
      have map := (incoming.restrict t j i Q G r (v 1) c Y R v tj iq₀ ig₀ ir ia tag tc src.1).2 g tg₀
      obtain_dep ⟨move,param,fix⟩ := incoming.marks t j (w 0) (w 1) tj tδ ta
      have oldH {k} (hk : Rd_entry_d t k H') : k = w 0 := hf.2 t k (w 0) ((keep ht (hr t k)).mp hk) tδ
      have oldA {a} (ha : Rd_entry_d t a As') : a = w 1 := af₀.2 t a (w 1) ((keep ht (ar t a)).mp ha) ta
      exact ⟨fun k l tk hl => (oldH tk).symm ▸ (tipH hl).symm ▸ (map (w 0) β).mpr ⟨hδ,move⟩,
        fun k tk x hx => (map x x).mpr ⟨tr (w 0) hδ x (oldH tk ▸ hx),fix x (oldH tk ▸ hx)⟩,
        fun p q tp hq => (oldA tp).symm ▸ (tipA hq).symm ▸ (map (w 1) b).mpr ⟨ha,param⟩⟩
  have run' : Cl_stage_run_native_d K ω Ω z E η U A B H' As' L' P' := by
    refine_pack ⟨af.1,af.2,bf.1,bf.2,hA.2.1,hA.2.2,?_,packages,?_,next_carrier,
      fun i G t s f k l ig tf => (values i G t s f ig tf).1 k l,
      fun i G t s f k ig tf => (values i G t s f ig tf).2.1 k,
      fun i G t s f a b ig tf => (values i G t s f ig tf).2.2 a b,
      ?_,hH.2.1,hH.2.2,lf',ld',?_,?_,?_⟩
    · intro i Q G iq ig
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,_,_,_⟩ := cols i Q G iq ig
      exact d
    · intro i l Q G Q' G' iq ig lq lg t s f g tf tg
      obtain_dep ⟨p,tp,fp⟩ := restrict iq ig tf
      obtain_dep ⟨q,tq,gq⟩ := restrict lq lg tg
      have eq := unique tp tq
      subst q
      exact ⟨p,tp,fun c X R d Y S tc td sx sy => ⟨fp c X R tc sx,gq d Y S td sy⟩⟩
    · intro t s hs ts
      exact (ur t s).mpr ⟨oη.transitive s hs t ts,hs,.inr ts⟩
    · intro t f tf x y xy
      rcases (lr t t f).mp tf with tf | ⟨eq,⟨_,rfl⟩ | tf⟩
      · exact diagonal t f tf x y xy
      · exact ((er x y).mp xy).2
      · exact (no (eq ▸ (incoming.common.2 t).mpr ⟨f,tf⟩)).elim
    · intro t k tk
      exact ((hr t k).mp tk).elim (small t k) (fun e => e.2.symm ▸ βΩ)
    · intro t s k l ts tk sl
      rcases (hr s l).mp sl with sl | ⟨eq,el⟩
      · have hs := (hd s).mpr ⟨l,sl⟩
        exact strict t s k l ts ((keep (ord.ordinal.transitive s hs t ts) (hr t k)).mp tk) sl
      · subst s l
        exact higher t k ((keep ts (hr t k)).mp tk)
  refine_pack ⟨η,U,A,B,H',As',L',P',p,hη,run',pre,fun t f ht => (lr t α f).trans ⟨?_,?_⟩,last,tag⟩
  · rintro (edge | ⟨_,⟨eq,_⟩ | edge⟩)
    · exact (no (bound ord ld edge).2).elim
    · exact (no (eq ▸ ht)).elim
    · exact edge
  · exact fun edge => .inr ⟨rfl,.inr edge⟩

end YesMetaZFC.SetTheory.Pmax
