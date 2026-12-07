import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySequence

/-! # 追加记录与固定输入迭代的逐箭头识别 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 递归图的局部小行是固定输入在该长度上的实际限制。 -/
set_predicate Il_input_prefix_d / il_input_prefix_m (ω T Q G α H) in M using Z, I, Z.1 :=
  ⟪∃ U A B,
    it_diagram_sat_l(ω,α,U,A,B) ∧ il_history_sequence_sat_l(ω,α,U,A,B,H) ∧
    (∀ i j, esp_entry(i,j,U) ↔ j ∈ α ∧ esp_entry(i,j,T)) ∧
    (∀ i c, esp_entry(i,c,A) ↔ i ∈ α ∧ esp_entry(i,c,Q)) ∧
    ∀ i j f, It_map_d(B,i,j,f) ↔ j ∈ α ∧ It_map_d(G,i,j,f)⟫

/-- 两张图在旧段一致。若每条新入边都经过一条共同的末腿，则新入边也逐条一致。
    后继取上一行为共同末腿的源，极限可直接使用输入腿。 -/
theorem il_input_arrow_align_l {ω γ T Q G α β T' Q' G' : M.Domain}
    (fixed : It_diagram_d I ω γ T Q G) (next : It_diagram_d I ω β T' Q' G')
    (hα : M.mem α γ) (succ : M.SuccessorOf β α)
    (order : ∀ i j, Rd_entry_d i j T' ↔ M.mem j β ∧ Rd_entry_d i j T)
    (models : ∀ i c, Rd_entry_d i c Q' ↔ M.mem i β ∧ Rd_entry_d i c Q)
    (old : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
    (legs : ∀ i, M.mem i α → ∃ k g t, M.mem k α ∧
      It_map_d G i k g ∧ It_map_d G k α t ∧ It_map_d G' k α t) :
    ∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
  have final i f g (h : It_map_d G i α f) (h' : It_map_d G' i α g) : f = g := by
    have iγ := (fixed.order.bound i α (fixed.map_bound_l Z h)).1
    have iβ := (next.order.bound i α (next.map_bound_l Z h')).1
    obtain_dep ⟨a,X,R,ia,mx⟩ := fixed.model_l Z iγ
    obtain_dep ⟨b,Y,S,ab,my⟩ := fixed.model_l Z hα
    have na := (models i a).mpr ⟨iβ,ia⟩
    have nb := (models α b).mpr ⟨succ.predecessor_mem,ab⟩
    have ef := fixed.elementary i α f a X R b Y S h ia ab mx my
    have eg := next.elementary i α g a X R b Y S h' na nb mx my
    have same x (hx : M.mem x X) : ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g := by
      rcases fixed.order.forward i α (fixed.map_bound_l Z h) with eq | lt
      · subst i
        obtain_dep ⟨y,_,xy⟩ := ef.1.1.2.2 x hx
        obtain_dep ⟨z,_,xz⟩ := eg.1.1.2.2 x hx
        have ey := fixed.identity α f h x y xy
        have ez := next.identity α g h' x z xz
        exact ⟨y,xy,(ez.symm.trans ey) ▸ xz⟩
      · obtain_dep ⟨k,p,t,hk,pk,tk,tk'⟩ := legs i lt
        obtain_dep ⟨d,D,U,kd,md⟩ := fixed.model_l Z ((fixed.order.bound i k (fixed.map_bound_l Z pk)).2)
        have ep := fixed.elementary i k p a X R d D U pk ia kd mx md
        have et := fixed.elementary k α t d D U b Y S tk kd ab md my
        obtain_dep ⟨y,hy,xy⟩ := ep.1.1.2.2 x hx
        obtain_dep ⟨z,_,yz⟩ := et.1.1.2.2 y hy
        exact ⟨z,fixed.comp i k α p t f pk tk h x y z xy yz,
          next.comp i k α p t g ((old i k p hk).mpr pk) tk' h' x y z xy yz⟩
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 ef.1.1.1.1 eg.1.1.1.1
    intro x y
    exact ⟨fun xy => by
      obtain_dep ⟨z,xz,zg⟩ := same x (ef.1.1.input_mem_of_pairMember xy)
      exact ef.1.1.1.2 x z y xz xy ▸ zg,
      fun xy => by
        obtain_dep ⟨z,zf,xz⟩ := same x (eg.1.1.input_mem_of_pairMember xy)
        exact eg.1.1.1.2 x z y xz xy ▸ zf⟩
  intro i j f
  constructor
  · intro h
    obtain_dep ⟨hj,ij⟩ := (order i j).mp (next.map_bound_l Z h)
    refine ⟨hj,?_⟩
    rcases (succ j).mp hj with lt | eq
    · exact (old i j f lt).mp h
    · have e := Z.1.eq_of_same_members j α eq
      subst j
      obtain_dep ⟨g,hg⟩ := fixed.map_l Z ij
      exact final i g f hg h ▸ hg
  · rintro ⟨hj,h⟩
    rcases (succ j).mp hj with lt | eq
    · exact (old i j f lt).mpr h
    · have e := Z.1.eq_of_same_members j α eq
      subst j
      obtain_dep ⟨g,hg⟩ := next.map_l Z ((order i α).mpr ⟨hj,fixed.map_bound_l Z h⟩)
      exact (final i f g h hg).symm ▸ hg

/-- 两类追加共用同一识别。只读取旧段与共同的末腿，先识别序和结构码，再识别全部箭头。 -/
theorem il_input_append_align_l {ω γ T Q G α β U A U' A' B' H c : M.Domain}
    (fixed : It_diagram_d I ω γ T Q G) (next : It_diagram_d I ω β U' A' B')
    (linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T)
    (ha : M.mem α γ) (s : M.SuccessorOf β α) (ac : Rd_entry_d α c Q)
    (seq : Il_history_sequence_d Z (ω := ω) (α := β) (T := U') (Q := A') (G := B') H)
    (ord : ∀ i j, Rd_entry_d i j U ↔ M.mem j α ∧ Rd_entry_d i j T)
    (mdl : ∀ i x, Rd_entry_d i x A ↔ M.mem i α ∧ Rd_entry_d i x Q)
    (ext : ∀ i j, Rd_entry_d i j U' ↔ Rd_entry_d i j U ∨ j = α ∧ (i = α ∨ M.mem i α))
    (new : ∀ i x, Rd_entry_d i x A' ↔ Rd_entry_d i x A ∨ i = α ∧ x = c)
    (old : ∀ i j f, M.mem j α → (It_map_d B' i j f ↔ It_map_d G i j f))
    (legs : ∀ i, M.mem i α → ∃ k g t, M.mem k α ∧
      It_map_d G i k g ∧ It_map_d G k α t ∧ It_map_d B' k α t) :
    Il_input_prefix_d Z ω T Q G β H := by
  have order i j : Rd_entry_d i j U' ↔ M.mem j β ∧ Rd_entry_d i j T := by
    constructor
    · intro h
      rcases (ext i j).mp h with h | ⟨e,p⟩
      · exact ⟨(s j).mpr (.inl ((ord i j).mp h).1),((ord i j).mp h).2⟩
      · subst j
        exact ⟨s.predecessor_mem,p.elim (fun e => e.symm ▸ fixed.order.refl α ha) (linear i α ha)⟩
    · rintro ⟨hj,h⟩
      rcases (s j).mp hj with p | p
      · exact (ext i j).mpr (.inl ((ord i j).mpr ⟨p,h⟩))
      · have e := Z.1.eq_of_same_members j α p
        subst j
        exact (ext i α).mpr (.inr ⟨rfl,fixed.order.forward i α h⟩)
  have models i x : Rd_entry_d i x A' ↔ M.mem i β ∧ Rd_entry_d i x Q := by
    constructor
    · intro h
      rcases (new i x).mp h with h | ⟨rfl,rfl⟩
      · exact ⟨(s i).mpr (.inl ((mdl i x).mp h).1),((mdl i x).mp h).2⟩
      · exact ⟨s.predecessor_mem,ac⟩
    · rintro ⟨hi,h⟩
      rcases (s i).mp hi with p | p
      · exact (new i x).mpr (.inl ((mdl i x).mpr ⟨p,h⟩))
      · have e := Z.1.eq_of_same_members i α p
        subst i
        exact (new α x).mpr (.inr ⟨rfl,fixed.model_function.2 α x c h ac⟩)
  exact_pack ⟨U',A',B',next,seq,order,models,il_input_arrow_align_l Z fixed next ha s order models old legs⟩

/-- 由固定输入中的原腿追加极限记录。小行仍是原图的逐项限制，大行保留全部原始极限覆盖。 -/
theorem il_input_append_limit_l {ω γ T Q G α H : M.Domain}
    (hw : M.IsOmega ω) (fixed : It_diagram_d I ω γ T Q G)
    (linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T)
    (limits : Il_input_limits_d Z γ Q G)
    (ha : M.mem α γ) (lim : M.IsLimitOrdinal α)
    (pre : Il_input_prefix_d Z ω T Q G α H) :
    ∃ H' r, ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) α ∧
      Il_input_prefix_d Z ω T Q G (v 0) H' ∧
      (∀ i s, Rd_entry_d i s H' ↔ Rd_entry_d i s H ∨ i = α ∧ s = r) ∧
      ∃ d Y W, Rd_entry_d α d (v 4) ∧ Smdl_d I d Y W ∧
        ∀ y, M.mem y Y → ∃ i g x, M.mem i α ∧ It_map_d (v 5) i α g ∧ Rd_entry_d x y g := by
  obtain_dep ⟨U,A,B,small,seq,ord,mdl,maps⟩ := pre
  have br : It_branch_d α U α := by
    refine ⟨fun _ h => h,?_,fun i j h _ => (small.order.bound i j h).1,fun i hi => ⟨i,hi,.inl rfl⟩⟩
    intro i j hi hj
    rcases lim.1.wellOrder.linear.compare i hi j hj with e | lt | gt
    · have e := Z.1.eq_of_same_members i j e
      subst j
      exact .inl (small.order.refl i hi)
    · exact .inl ((ord i j).mpr ⟨hj,linear i j (fixed.order.ordinal.transitive α ha j hj) lt⟩)
    · exact .inr ((ord j i).mpr ⟨hi,linear j i (fixed.order.ordinal.transitive α ha i hi) gt⟩)
  obtain_dep ⟨c,X,R,ac,mx⟩ := fixed.model_l Z ha
  obtain_dep ⟨P,cone,legs⟩ := il_input_limit_l Z fixed linear limits ha lim ac mx
    (fun i x h => ((mdl i x).mp h).2) (fun i j f h => ((maps i j f).mp h).2)
  obtain_dep ⟨H',r,v,code,s,frame,seq',out,rows,⟨e,arrows⟩,entries,d,Y,W,ad,my,cover⟩ :=
    il_history_append_limit_l Z hw lim small br seq cone
  have old i j f (hj : M.mem j α) : It_map_d (v 3) i j f ↔ It_map_d G i j f :=
    (arrows i j f).trans ⟨fun x => x.elim (fun t => ((maps i j f).mp t).2)
      (fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) α (h.1 ▸ hj)).elim),
      fun t => .inl ((maps i j f).mpr ⟨hj,t⟩)⟩
  have shared i (hi : M.mem i α) : ∃ k g t, M.mem k α ∧
      It_map_d G i k g ∧ It_map_d G k α t ∧ It_map_d (v 3) k α t := by
    have iγ := fixed.order.ordinal.transitive α ha i hi
    obtain_dep ⟨g,ig⟩ := fixed.map_l Z (fixed.order.refl i iγ)
    obtain_dep ⟨t,it⟩ := fixed.map_l Z (linear i α ha hi)
    exact_pack ⟨i,g,t,hi,ig,it,(arrows i α t).mpr (.inr ⟨rfl,.inr ((legs i t).mpr ⟨hi,it⟩)⟩)⟩
  exact_pack ⟨H',r,v,code,s,il_input_append_align_l Z fixed frame.small linear ha s ac seq' ord mdl out rows old shared,
    entries,d,Y,W,ad,my,cover⟩

/-- 原输入的第一行和根成员截面相同。根记录中的两张小图恰为该输入的长度一前缀。 -/
theorem il_input_root_l {ω γ T Q G z d D V c N R m : M.Domain}
    (hw : M.IsOmega ω) (fixed : It_diagram_d I ω γ T Q G) (hz : ∀ x, ¬ M.mem x z)
    (zγ : M.mem z γ) (zd : Rd_entry_d z d Q)
    (sub : Ssub_d I c d N R D V) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) :
    ∃ H r, ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) z ∧ Rd_entry_d z r H ∧
      Il_input_prefix_d Z ω T Q G (v 0) H ∧
      Rd_entry_d z d (v 2) ∧ Rd_entry_d z c (v 4) ∧ Rd_entry_d z m (v 6) ∧
      ∃ f, Rd_entry_d z f (v 7) ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x D ∧ x = y := by
  obtain_dep ⟨a,r,H,v,ha,s,code,zr,frame,seq,vd,vc,vm,f,zf,identity⟩ := il_history_root_l Z hw sub hm cut
  have eq := Z.1.eq_of_same_members a z fun x => iff_of_false (ha x) (hz x)
  subst a
  have one {i} (h : M.mem i (v 0)) : i = z :=
    ((s i).mp h).elim (fun h => (hz i h).elim) (Z.1.eq_of_same_members i z)
  have order i j : Rd_entry_d i j (v 1) ↔ M.mem j (v 0) ∧ Rd_entry_d i j T := by
    constructor
    · intro h
      obtain_dep ⟨hi,hj⟩ := frame.small.order.bound i j h
      exact ⟨hj,(one hi).symm ▸ (one hj).symm ▸ fixed.order.refl z zγ⟩
    · rintro ⟨hj,h⟩
      have ej := one hj
      subst j
      have ei : i = z := (fixed.order.forward i z h).elim id (fun h => (hz i h).elim)
      exact ei.symm ▸ frame.small.order.refl z hj
  have model i x : Rd_entry_d i x (v 2) ↔ M.mem i (v 0) ∧ Rd_entry_d i x Q := by
    constructor
    · intro h
      have hi := (frame.small.model_domain i).mpr ⟨x,h⟩
      have eq := one hi
      subst i
      exact ⟨hi,(frame.small.model_function.2 z x d h vd).symm ▸ zd⟩
    · rintro ⟨hi,h⟩
      have eq := one hi
      subst i
      exact (fixed.model_function.2 z x d h zd).symm ▸ vd
  have maps := il_input_arrow_align_l Z fixed frame.small zγ s order model
    (fun _ j _ hj => (hz j hj).elim) (fun i hi => (hz i hi).elim)
  exact_pack ⟨H,r,v,code,s,zr,⟨v 1,v 2,v 3,frame.small,seq,order,model,maps⟩,vd,vc,vm,f,zf,identity⟩

end YesMetaZFC.SetTheory.Pmax
