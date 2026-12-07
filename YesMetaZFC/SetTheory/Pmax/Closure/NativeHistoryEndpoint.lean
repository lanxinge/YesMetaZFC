import YesMetaZFC.SetTheory.Pmax.Closure.NativeDiagramImage
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit

/-! # 准备行内追记已识别的普通极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 根据实际前缀和极限腿列，在行内构造延长后恰好同一张模型图和箭头图。
    末模型的恒等边只需原载体的恒等函数。 -/
theorem cl_history_endpoint_graphs_l (Z : M.Models ZF) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ T₀ N₀ G₀ d Y S L : W.Domain} {α T N G H : M.Domain}
    (lim : W.IsLimitOrdinal κ) (diag : It_diagram_d (kp_pair_l k) ω κ T₀ N₀ G₀)
    (lin : ∀ t s, W.mem s κ → W.mem t s → Rd_entry_d t s T₀)
    (len : M.SuccessorOf α (e κ))
    (h : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (e ω) α T N G)
    (linear : ∀ t s, M.mem s α → M.mem t s → Rd_entry_d t s T)
    (tip : Rd_entry_d (e κ) (e d) N) (sm : Smdl_d (kp_pair_l k) d Y S)
    (lf : W.IsSetFunction (kp_pair_l k) L) (ld : W.IsDomainOf (kp_pair_l k) κ L)
    (legs : ∀ t f, M.mem t (e κ) → (It_map_d G t (e κ) f ↔ Rd_entry_d t f (e L)))
    (keep : ∀ t, M.mem t (e κ) → Co_history_stage_same_d t (e N₀) N (e G₀) G H H) :
    ∃ a U Q F, W.SuccessorOf a κ ∧ e a = α ∧ e U = T ∧ e Q = N ∧ e F = G := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l k
  have mem {x y : W.Domain} := image_member_l e ei full (a := x) (b := y)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have arrow {i j f : W.Domain} : It_map_d G₀ i j f ↔ It_map_d (e G₀) (e i) (e j) (e f) :=
    cl_image_it_map_iff_l K k e ei full
  obtain_dep ⟨a,U,sa,order,us⟩ := it_limit_order_l k diag.order lim
    (co_linear_full_l k.1 diag.order lin)
  have asc := image_successor_l (hEN := K.1) e ei full k.1 sa
  have ea : e a = α := K.1.eq_of_same_members _ _ fun x => (asc x).trans (len x).symm
  have linU i j (ja : W.mem j a) (ij : W.mem i j) : Rd_entry_d i j U := by
    rcases (sa j).mp ja with jk | eq
    · exact (us i j).mpr (.inl (lin i j jk ij))
    · have ej := k.1.eq_of_same_members j κ eq
      subst j
      exact (us i κ).mpr (.inr ⟨rfl,.inr ij⟩)
  have oU := cl_linear_order_image_l K k e ei full order linU
  have linearU i j (ja : M.mem j (e a)) (ij : M.mem i j) : Rd_entry_d i j (e U) := by
    obtain ⟨j,jₐ,rfl⟩ := (full a j).mp ja
    obtain ⟨i,ij₀,rfl⟩ := (full j i).mp ij
    exact (rd i j U).mp (linU i j jₐ ij₀)
  have urel : M.IsSetRelation (kp_pair_l K) (e U) := oU.relation
  have eU : e U = T := urel.eq_of_pairMember_iff Z.1 h.order.relation (fun i j => ⟨fun ij => by
    have ja : M.mem j α := ea ▸ (oU.bound i j ij).2
    exact (oU.forward i j ij).elim (fun eq => eq.symm ▸ h.order.refl j ja) (linear i j ja),
    fun ij => by
      have ja : M.mem j (e a) := ea.symm ▸ (h.order.bound i j ij).2
      exact (h.order.forward i j ij).elim (fun eq => eq.symm ▸ oU.refl j ja) (linearU i j ja)⟩)
  obtain_dep ⟨Q,q,qs⟩ := Structure.IsSequenceOfLength.exists_append (value := d) k I
    ⟨diag.order.ordinal,diag.model_function,diag.model_domain⟩ order.ordinal sa
  have q' := cl_fn_domain_image_l K k e ei full q.2.1 q.2.2
  have eq_at {A F F' : M.Domain} (fn : M.IsSetFunction (kp_pair_l K) F)
      (fn' : M.IsSetFunction (kp_pair_l K) F') (dom : M.IsDomainOf (kp_pair_l K) A F)
      (dom' : M.IsDomainOf (kp_pair_l K) A F')
      (sub : ∀ x y, Rd_entry_d x y F → Rd_entry_d x y F') : F = F' := by
    refine fn.1.eq_of_pairMember_iff Z.1 fn'.1 fun x y => ⟨sub x y,fun xy => ?_⟩
    obtain ⟨b,xb⟩ := (dom x).mp ((dom' x).mpr ⟨y,xy⟩)
    exact fn'.2 x b y (sub x b xb) xy ▸ xb
  have eQ : e Q = N := eq_at q'.1 h.model_function (ea ▸ q'.2) h.model_domain (fun i c ic => by
    obtain_dep ⟨i,c,hic,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full ic
    rcases (qs i c).mp hic with old | ⟨hi,hc⟩
    · have ik := (diag.model_domain i).mpr ⟨c,old⟩
      exact ((keep _ (mem.mpr ik)).model _).mp ((rd i c N₀).mp old)
    · subst i c
      exact tip)
  obtain_dep ⟨v,vf,vs⟩ := fn0_identity_l k Y
  obtain_dep ⟨F,ff,fd,fs⟩ := it_finish_maps_kp_l k diag.order diag.map_function diag.map_domain
    (fun _ h => h) lf ld (e := v) us order.relation
  have f' := cl_fn_domain_image_l K k e ei full ff fd
  have iv := image_fn0_weak_l k K.1 e ei full vf
  have ev (g : M.Domain) (kg : It_map_d G (e κ) (e κ) g) : e v = g := by
    have ms := image_smdl_l e ei full k K sm
    have gm := h.elementary _ _ _ _ _ _ _ _ _ kg tip tip ms ms
    apply iv.ext_l Z.1 (fn0_of_function_l K gm.1.1)
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := iv.2.1 x hx
    obtain_dep ⟨z,_,xz⟩ := gm.1.1.2.2 x hx
    obtain ⟨x₀,_,rfl⟩ := (full Y x).mp hx
    obtain ⟨y₀,_,rfl⟩ := (full Y y).mp (iv.bound_l xy).2
    have eq := ((vs x₀ y₀).mp ((rd x₀ y₀ v).mpr xy)).2
    have zy := (h.identity _ _ kg _ _ xz).symm.trans (congrArg e eq)
    exact ⟨e y₀,xy,zy ▸ xz⟩
  have eF : e F = G := eq_at f'.1 h.map_function (eU ▸ f'.2) h.map_domain (fun r f rf => by
    obtain_dep ⟨r,f,hrf,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full rf
    have rU := (fd r).mpr ⟨f,hrf⟩
    obtain_dep ⟨i,j,tag⟩ := order.relation r rU
    have tf : It_map_d F i j f := ⟨r,tag,hrf⟩
    have tr := image_kpair_l e full tag
    have toEntry (hf : It_map_d G (e i) (e j) (e f)) : Rd_entry_d (e r) (e f) G := by
      obtain_dep ⟨s,tag,sf⟩ := hf
      exact kpair_unique_l M K.1 tag tr ▸ sf
    apply toEntry
    rcases (fs i j f).mp tf with old | ⟨hj,last⟩
    · obtain_dep ⟨s,tag,sf⟩ := (show ∃ s, KPair_d W s i j ∧ Rd_entry_d s f G₀ from old)
      have ij : Rd_entry_d i j T₀ := ⟨s,tag,(diag.map_domain s).mpr ⟨f,sf⟩⟩
      have jk := mem.mpr (diag.order.bound i j ij).2
      have le := (diag.order.forward i j ij).imp (congrArg e) mem.mpr
      exact ((keep _ jk).arrows _ le _).mp (arrow.mp old)
    · subst j
      rcases last with ⟨hi,hf⟩ | last
      · subst i f
        obtain ⟨g,kg⟩ := h.map_l Z (h.order.refl (e κ) len.predecessor_mem)
        exact (ev g kg).symm ▸ kg
      · exact (legs _ _ (mem.mpr ((ld i).mpr ⟨f,last⟩))).mpr ((rd i f L).mp last))
  exact_pack ⟨a,U,Q,F,sa,ea,eU,eQ,eF⟩

end YesMetaZFC.SetTheory.Pmax
