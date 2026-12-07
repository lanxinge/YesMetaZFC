import YesMetaZFC.SetTheory.Pmax.Closure.StageColumnTables

/-! # 保留旧模型与旧箭头的同时阶段延长 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 新阶段的真实入腿。图 `C` 存各列目标及其全部初等入腿，图 `D` 存共同入腿。 -/
structure Cl_stage_incoming_d (ω Ω z α Qs Gs H As E β b F' N' J' X' C D : M.Domain) : Prop where
  columns : M.IsSetFunction I C ∧ M.IsDomainOf I ω C
  common : M.IsSetFunction I D ∧ M.IsDomainOf I α D
  fans : ∀ i Q G r Y, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i r C → Rd_entry_d i Y N' →
    ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
      It_embedding_d I ω α Q G (v 0) Y (v 2) (v 3)
  transport : ∀ t j δ a F N J X, Rd_entry_d t j D → Cl_limit_row_table_d CM ω Ω z δ a E F N J X →
    Rd_entry_d t δ H → Rd_entry_d t a As →
    (∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R) →
    Rd_entry_d δ β j ∧ Rd_entry_d a b j ∧ (∀ x, M.mem x δ → Rd_entry_d x x j) ∧
    ∀ i Y A, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d Y A j ∧
      ∃ Q G r f c R, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i r C ∧
        Rt_tuple_d v r ∧ Rd_entry_d t f (v 3) ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R ∧
        ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j

/-- 把新行表及全部实际入腿追加到原阶段史。原模型和箭头保持逐项相同。 -/
theorem Cl_stage_columns_d.append_l
    {ω Ω z α T Qs Gs H As L E β b F' N' J' X' C D : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (lin : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (hh : M.IsSetFunction I H) (hd : M.IsDomainOf I α H)
    (lf : M.IsSetFunction I L) (ld : M.IsDomainOf I T L)
    (new : Cl_limit_row_table_d CM ω Ω z β b E F' N' J' X')
    (inlet : Cl_stage_incoming_d CM ω Ω z α Qs Gs H As E β b F' N' J' X' C D) :
    ∃ η U A B H' As' L' e, M.SuccessorOf η α ∧ Cl_stage_columns_d CM ω Ω z η U A B H' As' L' E ∧
      (∀ t s, M.mem s η → M.mem t s → Rd_entry_d t s U) ∧
      M.IsSetFunction I H' ∧ M.IsDomainOf I η H' ∧ M.IsSetFunction I L' ∧ M.IsDomainOf I U L' ∧
      (∀ t s, Rd_entry_d t s U ↔ Rd_entry_d t s T ∨ s = α ∧ (t = α ∨ M.mem t α)) ∧
      (∀ t k, Rd_entry_d t k H' ↔ Rd_entry_d t k H ∨ t = α ∧ k = β) ∧
      (∀ t a, Rd_entry_d t a As' ↔ Rd_entry_d t a As ∨ t = α ∧ a = b) ∧
      (∀ t s j, It_map_d L' t s j ↔ It_finish_d α L D e t s j) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x X' ∧ x = y) ∧
      ∀ i Q' G', Rd_entry_d i Q' A → Rd_entry_d i G' B →
        ∃ Q G r u, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i r C ∧
          Rt_tuple_d v r ∧ Rd_entry_d i (v 1) N' ∧ Smem_d I (v 0) (v 1) (v 2) ∧
          (∀ t c, Rd_entry_d t c Q' ↔ Rd_entry_d t c Q ∨ t = α ∧ c = v 0) ∧
          (∀ t s f, It_map_d G' t s f ↔ It_finish_d α G (v 3) u t s f) := by
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Q,oq⟩ := (h.models.2 o).mp ow
  obtain_dep ⟨G,og⟩ := (h.arrows.2 o).mp ow
  have ord := (h.diagram o Q G oq og).order
  have no := KP.mem_irrefl_d K α
  obtain ⟨η,hη⟩ := KP.exists_successor K α
  have oh := KP.successor_isOrdinal K ord.ordinal hη
  have idx t : M.mem t η ↔ M.mem t α ∨ t = α := (hη t).trans <|
    or_congr Iff.rfl ⟨Z.1.eq_of_same_members t α,fun e => e ▸ fun _ => Iff.rfl⟩
  obtain_dep ⟨U,order,ur,_⟩ := it_linear_order_l K oh
  have lin' t s (hs : M.mem s η) (ts : M.mem t s) := (ur t s).mpr ⟨oh.transitive s hs t ts,hs,Or.inr ts⟩
  have us t s : Rd_entry_d t s U ↔ Rd_entry_d t s T ∨ s = α ∧ (t = α ∨ M.mem t α) := by
    constructor
    · intro ts
      obtain_dep ⟨ht,hs,rel⟩ := (ur t s).mp ts
      rcases (idx s).mp hs with hs | rfl
      · exact Or.inl (rel.elim (fun e => e.symm ▸ ord.refl s hs) (lin t s hs))
      · exact Or.inr ⟨rfl,((idx t).mp ht).elim Or.inr Or.inl⟩
    · rintro (ts | ⟨eq,ht⟩)
      · have p := ord.bound t s ts
        exact (ur t s).mpr ⟨(idx t).mpr (.inl p.1),(idx s).mpr (.inl p.2),ord.forward t s ts⟩
      · subst s
        exact (ur t α).mpr ⟨(idx t).mpr (ht.elim Or.inr Or.inl),hη.predecessor_mem,ht⟩
  obtain_dep ⟨H',hf,hr⟩ := Structure.IsSequenceOfLength.exists_append (value := β) K I ⟨ord.ordinal,hh,hd⟩ oh hη
  obtain_dep ⟨As',af,ar⟩ := Structure.IsSequenceOfLength.exists_append (value := b) K I
    ⟨ord.ordinal,h.parameters.1,h.parameters.2⟩ oh hη
  obtain_dep ⟨e,he,er⟩ := smap_identity_l I Z (X := X') (c := X') hw
  obtain_dep ⟨L',lf',ld',lr⟩ := it_finish_maps_l Z ord lf ld (fun _ ht => ht)
    inlet.common.1 inlet.common.2 (e := e) us order.relation
  obtain_dep ⟨A,B,af₀,bf₀,cols⟩ := cl_append_column_tables_l CM hw h hη order us new.toCl_row_core_d
    inlet.columns.2 inlet.fans
  have pull {Q₀ Q₁ d t c : M.Domain} (qr : ∀ t c, Rd_entry_d t c Q₁ ↔ Rd_entry_d t c Q₀ ∨ t = α ∧ c = d)
      (ht : M.mem t α) (tc : Rd_entry_d t c Q₁) : Rd_entry_d t c Q₀ :=
    ((qr t c).mp tc).elim id (fun e => (no (e.1 ▸ ht)).elim)
  have older {G₀ G₁ P u t s f : M.Domain}
      (gr : ∀ t s f, It_map_d G₁ t s f ↔ It_finish_d α G₀ P u t s f)
      (hs : M.mem s α) (r : It_map_d G₁ t s f) : It_map_d G₀ t s f :=
    ((gr t s f).mp r).elim id (fun e => (no (e.1 ▸ hs)).elim)
  have newtip {Q₀ Q₁ d c : M.Domain}
      (dom : M.IsDomainOf I α Q₀) (qr : ∀ t c, Rd_entry_d t c Q₁ ↔ Rd_entry_d t c Q₀ ∨ t = α ∧ c = d)
      (ac : Rd_entry_d α c Q₁) : c = d :=
    ((qr α c).mp ac).elim (fun e => (no ((dom α).mpr ⟨c,e⟩)).elim) And.right
  have terminal t j (tj : Rd_entry_d t j D) := by
    have ht := (inlet.common.2 t).mpr ⟨j,tj⟩
    exact h.stage t ht
  have here i Y (iy : Rd_entry_d i Y N') : M.mem Y X' := by
    have iw := (new.models.2 i).mpr ⟨Y,iy⟩
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,lW⟩ := (new.models.2 l).mp lw
    obtain_dep ⟨L,iL⟩ := (new.ideals.2 i).mp iw
    obtain_dep ⟨V,lV⟩ := (new.ideals.2 l).mp lw
    exact (new.union Y).mpr ⟨l,lw,W,lW,(new.link s.predecessor_mem iy iL lW lV).1⟩
  have stages t (ht : M.mem t η) : ∃ δ a F N J X, Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧
      Rd_entry_d t δ H' ∧ Rd_entry_d t a As' ∧ ∀ i Q', Rd_entry_d i Q' A →
        ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q' ∧ Smem_d I c Y R := by
    rcases (idx t).mp ht with ht | eq
    · obtain_dep ⟨δ,a,F,N,J,X,old,tδ,ta,stage⟩ := h.stage t ht
      refine_pack ⟨δ,a,F,N,J,X,old,(hr t δ).mpr (.inl tδ),(ar t a).mpr (.inl ta),?_⟩
      intro i Q' iq'
      obtain_dep ⟨G',ig'⟩ := (bf₀.2 i).mp ((af₀.2 i).mpr ⟨Q',iq'⟩)
      obtain_dep ⟨Q,_,_,_,_,iq,_,_,_,_,_,_,_,qr,_,_⟩ := cols i Q' G' iq' ig'
      obtain_dep ⟨c,Y,R,iy,tc,src⟩ := stage i Q iq
      exact_pack ⟨c,Y,R,iy,(qr t c).mpr (.inl tc),src⟩
    · subst t
      refine_pack ⟨β,b,F',N',J',X',new,(hr α β).mpr (.inr ⟨rfl,rfl⟩),(ar α b).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro i Q' iq'
      obtain_dep ⟨G',ig'⟩ := (bf₀.2 i).mp ((af₀.2 i).mpr ⟨Q',iq'⟩)
      obtain_dep ⟨_,_,_,_,v,_,_,_,_,iy,src,_,_,qr,_,_⟩ := cols i Q' G' iq' ig'
      exact_pack ⟨v 0,v 1,v 2,iy,(qr α (v 0)).mpr (.inr ⟨rfl,rfl⟩),src⟩
  have last_row {i Q' Q G d Y R c W S : M.Domain} (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
      (src : Smem_d I d Y R) (qr : ∀ t c, Rd_entry_d t c Q' ↔ Rd_entry_d t c Q ∨ t = α ∧ c = d)
      (ac : Rd_entry_d α c Q') (sm : Smdl_d I c W S) : W = Y := by
    have e := newtip (h.diagram i Q G iq ig).model_domain qr ac
    exact (smdl_unique_l I (e ▸ sm) src.1).1
  have incoming {i Q G r P Y t j f c X R : M.Domain} {v : Fin 4 → M.Domain}
      (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) (ir : Rd_entry_d i r C) (tag : Rt_tuple_d v r)
      (iy : Rd_entry_d i Y N') (fan : It_embedding_d I ω α Q G (v 0) Y (v 2) P) (ev : v 3 = P)
      (tj : Rd_entry_d t j D) (tf : Rd_entry_d t f P) (tc : Rd_entry_d t c Q) (sm : Smdl_d I c X R) :
      Rd_entry_d X Y j ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j := by
    obtain_dep ⟨δ,a,F,N,J,W,old,tδ,ta,stage⟩ := terminal t j tj
    obtain_dep ⟨_,ix,_,_,_,_,_⟩ := h.stage_row_l CM old stage iq tc sm
    obtain_dep ⟨xy,Q₀,G₀,r₀,f₀,c₀,R₀,w,iq₀,ig₀,ir₀,tag₀,tf₀,tc₀,sm₀,vals⟩ :=
      (inlet.transport t j δ a F N J W tj old tδ ta stage).2.2.2 i X Y ix iy
    have rr := inlet.columns.1.2 i r₀ r ir₀ ir
    subst r₀
    have vv := rt_tuple_inj_l tag₀ tag
    have ff := fan.function.2 t f₀ f (ev ▸ vv ▸ tf₀) tf
    exact ⟨xy,ff ▸ vals⟩
  have bound {G₁ t s f : M.Domain} (gd : M.IsDomainOf I U G₁) (edge : It_map_d G₁ t s f) :
      M.mem t η ∧ M.mem s η := by
    obtain_dep ⟨r,tr,rf⟩ := edge
    exact order.bound t s ⟨r,tr,(gd r).mpr ⟨f,rf⟩⟩
  have cutoff {G₀ G₁ P u t f : M.Domain} (gd : M.IsDomainOf I T G₀) (ht : M.mem t α)
      (gs : ∀ t s f, It_map_d G₁ t s f ↔ It_finish_d α G₀ P u t s f)
      (edge : It_map_d G₁ t α f) : Rd_entry_d t f P := by
    rcases (gs t α f).mp edge with ⟨r,tag,rf⟩ | ⟨_,⟨eq,_⟩ | tf⟩
    · exact (no (ord.bound t α ⟨r,tag,(gd r).mpr ⟨f,rf⟩⟩).2).elim
    · exact (no (eq ▸ ht)).elim
    · exact tf
  have diag {G₀ G₁ P u f : M.Domain} (gd : M.IsDomainOf I T G₀) (pd : M.IsDomainOf I α P)
      (gs : ∀ t s f, It_map_d G₁ t s f ↔ It_finish_d α G₀ P u t s f)
      (edge : It_map_d G₁ α α f) : f = u := by
    rcases (gs α α f).mp edge with ⟨r,tag,rf⟩ | ⟨_,⟨_,eq⟩ | tf⟩
    · exact (no (ord.bound α α ⟨r,tag,(gd r).mpr ⟨f,rf⟩⟩).2).elim
    · exact eq
    · exact (no ((pd α).mpr ⟨f,tf⟩)).elim
  have next_common i l Q' G' A' B' (iq' : Rd_entry_d i Q' A) (ig' : Rd_entry_d i G' B)
      (lq' : Rd_entry_d l A' A) (lg' : Rd_entry_d l B' B) t s f g
      (tf : It_map_d G' t s f) (tg : It_map_d B' t s g) := by
    exact (show ∃ j, It_map_d L' t s j ∧ ∀ c X R d Y S, Rd_entry_d t c Q' → Rd_entry_d t d A' →
      Smdl_d I c X R → Smdl_d I d Y S →
      (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j) from by
      obtain_dep ⟨Q,G,r,u,v,iq,ig,ir,tag,iy,src,em,d,qr,gs,er₀⟩ := cols i Q' G' iq' ig'
      obtain_dep ⟨P,V,k,w,p,lp,lv,lk,pack,ly,sm,ep,d',pr,vs,er₁⟩ := cols l A' B' lq' lg'
      have d₀ := h.diagram i Q G iq ig
      have d₁ := h.diagram l P V lp lv
      have ht := (bound d.map_domain tf).1
      rcases (idx s).mp (bound d.map_domain tf).2 with hs | hs
      · have tf₀ := older gs hs tf
        have tg₀ := older vs hs tg
        have ht₀ := (ord.bound t s (d₀.map_bound_l Z tf₀)).1
        obtain_dep ⟨j,tj,read⟩ := h.common i l Q G P V iq ig lp lv t s f g tf₀ tg₀
        exact ⟨j,(lr t s j).mpr (.inl tj),fun c X R a Y S tc td sx sy => read c X R a Y S
          (pull qr ht₀ tc) (pull pr ht₀ td) sx sy⟩
      · subst s
        rcases (idx t).mp ht with ht₀ | ht₀
        · obtain_dep ⟨j,tj⟩ := (inlet.common.2 t).mp ht₀
          refine ⟨j,(lr t α j).mpr (.inr ⟨rfl,.inr tj⟩),fun c X R a Y S tc td sx sy => ?_⟩
          exact ⟨(incoming iq ig ir tag iy em rfl tj (cutoff d₀.map_domain ht₀ gs tf) (pull qr ht₀ tc) sx).2,
            (incoming lp lv lk pack ly ep rfl tj (cutoff d₁.map_domain ht₀ vs tg) (pull pr ht₀ td) sy).2⟩
        · subst t
          have fe := diag d₀.map_domain em.domain gs tf
          have ge := diag d₁.map_domain ep.domain vs tg
          refine ⟨e,(lr α α e).mpr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩),fun c X R a Y S tc td sx sy => ?_⟩
          have ex := last_row iq ig src qr tc sx
          have ey := last_row lp lv sm pr td sy
          have inc {i Y} (iy : Rd_entry_d i Y N') x (xy : M.mem x Y) : M.mem x X' :=
            (new.union x).mpr ⟨i,(new.models.2 i).mpr ⟨Y,iy⟩,Y,iy,xy⟩
          exact ⟨fun x y => (fe ▸ er₀ x y : Rd_entry_d x y f ↔ _).trans
              ⟨fun ⟨hx,eq⟩ => ⟨ex.symm ▸ hx,(er x y).mpr ⟨inc iy x hx,eq⟩⟩,
               fun ⟨hx,xy⟩ => ⟨ex ▸ hx,((er x y).mp xy).2⟩⟩,
            fun x y => (ge ▸ er₁ x y : Rd_entry_d x y g ↔ _).trans
              ⟨fun ⟨hy,eq⟩ => ⟨ey.symm ▸ hy,(er x y).mpr ⟨inc ly x hy,eq⟩⟩,
               fun ⟨hy,xy⟩ => ⟨ey ▸ hy,((er x y).mp xy).2⟩⟩⟩)
  have next_carrier i Q' t s j c X R d Y S (iq' : Rd_entry_d i Q' A) (tj : It_map_d L' t s j)
      (tc : Rd_entry_d t c Q') (sd : Rd_entry_d s d Q') (sx : Smdl_d I c X R) (sy : Smdl_d I d Y S) :
      Rd_entry_d X Y j := by
    obtain_dep ⟨G',ig'⟩ := (bf₀.2 i).mp ((af₀.2 i).mpr ⟨Q',iq'⟩)
    obtain_dep ⟨Q,G,r,u,v,iq,ig,ir,tag,iy,sm,em,_,qr,_,_⟩ := cols i Q' G' iq' ig'
    have d₀ := h.diagram i Q G iq ig
    rcases (lr t s j).mp tj with tj₀ | ⟨rfl,⟨rfl,rfl⟩ | tj₀⟩
    · obtain_dep ⟨k,kr,kj⟩ := tj₀
      have b := ord.bound t s ⟨k,kr,(ld k).mpr ⟨j,kj⟩⟩
      exact h.carrier i Q t s j c X R d Y S iq ⟨k,kr,kj⟩ (pull qr b.1 tc) (pull qr b.2 sd) sx sy
    · have ex := last_row iq ig sm qr tc sx
      have ey := last_row iq ig sm qr sd sy
      exact ex.symm ▸ ey.symm ▸ (er (v 1) (v 1)).mpr ⟨here i (v 1) iy,rfl⟩
    · have ht := (inlet.common.2 t).mpr ⟨j,tj₀⟩
      obtain_dep ⟨f,tf⟩ := (em.domain t).mp ht
      have eq := last_row iq ig sm qr sd sy
      exact eq.symm ▸ (incoming iq ig ir tag iy em rfl tj₀ tf (pull qr ht tc) sx).1
  have old_heights {t k : M.Domain} (ht : M.mem t α) (tk : Rd_entry_d t k H') : Rd_entry_d t k H :=
    ((hr t k).mp tk).elim id (fun e => (no (e.1 ▸ ht)).elim)
  have old_param {t a : M.Domain} (ht : M.mem t α) (ta : Rd_entry_d t a As') : Rd_entry_d t a As :=
    ((ar t a).mp ta).elim id (fun e => (no (e.1 ▸ ht)).elim)
  have last_height {k : M.Domain} (tk : Rd_entry_d α k H') : k = β :=
    ((hr α k).mp tk).elim (fun a => (no ((hd α).mpr ⟨k,a⟩)).elim) And.right
  have last_param {a : M.Domain} (ta : Rd_entry_d α a As') : a = b :=
    ((ar α a).mp ta).elim (fun e => (no ((h.parameters.2 α).mpr ⟨a,e⟩)).elim) And.right
  have next_values i G' t s f (ig' : Rd_entry_d i G' B) (edge : It_map_d G' t s f) :
      (∀ k m, Rd_entry_d t k H' → Rd_entry_d s m H' → Rd_entry_d k m f) ∧
      (∀ k, Rd_entry_d t k H' → ∀ x, M.mem x k → Rd_entry_d x x f) ∧
      (∀ a d, Rd_entry_d t a As' → Rd_entry_d s d As' → Rd_entry_d a d f) := by
    have iw := (bf₀.2 i).mpr ⟨G',ig'⟩
    obtain_dep ⟨Q',iq'⟩ := (af₀.2 i).mp iw
    obtain_dep ⟨Q,G,r,u,v,iq,ig,ir,tag,iy,sm,em,d,qr,gs,er₀⟩ := cols i Q' G' iq' ig'
    have d₀ := h.diagram i Q G iq ig
    rcases (idx s).mp (bound d.map_domain edge).2 with hs | rfl
    · have edge₀ := older gs hs edge
      have ht := (ord.bound t s (d₀.map_bound_l Z edge₀)).1
      exact ⟨fun k m tk sk => h.move i G t s f k m ig edge₀ (old_heights ht tk) (old_heights hs sk),
        fun k tk => h.fix i G t s f k ig edge₀ (old_heights ht tk),
        fun a b ta sb => h.parameter i G t s f a b ig edge₀ (old_param ht ta) (old_param hs sb)⟩
    · rcases (idx t).mp (bound d.map_domain edge).1 with ht | rfl
      · obtain_dep ⟨j,tj⟩ := (inlet.common.2 t).mp ht
        obtain_dep ⟨δ,a,F,N,J,X,old,tδ,ta,stage⟩ := terminal t j tj
        obtain_dep ⟨c,Y,R,iY,tc,src⟩ := stage i Q iq
        obtain_dep ⟨U,iU⟩ := (old.ideals.2 i).mp iw
        obtain_dep ⟨_,_,_,row,_⟩ := old.theory i Y U iY iU
        have val := (incoming iq ig ir tag iy em rfl tj (cutoff d₀.map_domain ht gs edge) tc src.1).2
        obtain_dep ⟨move,par,fix,_⟩ := inlet.transport t j δ a F N J X tj old tδ ta stage
        have aY := (old.toCl_row_core_d.parameter_l CM wf hw iY iU).1
        exact ⟨fun k m tk am => hh.2 t δ k tδ (old_heights ht tk) ▸ (last_height am).symm ▸
            (val δ β).mpr ⟨row.kappa_mem,move⟩,
          fun k tk x xk => (val x x).mpr ⟨row.transitive δ row.kappa_mem x (hh.2 t k δ (old_heights ht tk) tδ ▸ xk),
            fix x (hh.2 t k δ (old_heights ht tk) tδ ▸ xk)⟩,
          fun p q tp aq => h.parameters.1.2 t a p ta (old_param ht tp) ▸ (last_param aq).symm ▸
            (val a b).mpr ⟨aY,par⟩⟩
      · have fu := diag d₀.map_domain em.domain gs edge
        obtain_dep ⟨U,iU⟩ := (new.ideals.2 i).mp iw
        obtain_dep ⟨_,_,_,row,_⟩ := new.theory i (v 1) U iy iU
        have bY := (new.toCl_row_core_d.parameter_l CM wf hw iy iU).1
        exact ⟨fun k m tk am => (last_height tk).symm ▸ (last_height am).symm ▸ fu.symm ▸
            (er₀ β β).mpr ⟨row.kappa_mem,rfl⟩,
          fun k tk x xk => fu.symm ▸ (er₀ x x).mpr
            ⟨row.transitive β row.kappa_mem x (last_height tk ▸ xk),rfl⟩,
          fun a d ta ad => (last_param ta).symm ▸ (last_param ad).symm ▸ fu.symm ▸ (er₀ b b).mpr ⟨bY,rfl⟩⟩
  have history : Cl_stage_columns_d CM ω Ω z η U A B H' As' L' E :=
    ⟨af₀,bf₀,⟨af.2.1,af.2.2⟩,fun i Q' G' iq ig => by
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,_,_,_⟩ := cols i Q' G' iq ig
      exact d,stages,next_common,next_carrier,
      fun i G t s f k m ig tf => (next_values i G t s f ig tf).1 k m,
      fun i G t s f k ig tf => (next_values i G t s f ig tf).2.1 k,
      fun i G t s f a b ig tf => (next_values i G t s f ig tf).2.2 a b⟩
  refine_pack ⟨η,U,A,B,H',As',L',e,hη,history,lin',hf.2.1,hf.2.2,lf',ld',us,hr,ar,lr,er,?_⟩
  intro i Q' G' iq ig
  obtain_dep ⟨Q,G,r,u,v,iq,ig,ir,tag,iy,sm,_,_,qr,gs,_⟩ := cols i Q' G' iq ig
  exact_pack ⟨Q,G,r,u,v,iq,ig,ir,tag,iy,sm,qr,gs⟩

end YesMetaZFC.SetTheory.Pmax
