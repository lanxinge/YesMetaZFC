import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryLimit

/-! # 从真实序数递归图读取共尾前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {ω α T Q G : M.Domain}

/-- 第 i 项实际保存截至 i 的双行史。旧六表沿序数指标保持，输入小行由原表读取。 -/
structure Il_history_sequence_d (H : M.Domain) : Prop where
  function : M.IsSetFunction I H
  domain : M.IsDomainOf I α H
  rows : ∀ i r, Rd_entry_d i r H → ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) i ∧
    Il_frame_d I ω α T v ∧
    (∀ j x, Rd_entry_d j x (v 2) ↔ M.mem j (v 0) ∧ Rd_entry_d j x Q) ∧
    ∀ j k f, It_map_d (v 3) j k f ↔ M.mem k (v 0) ∧ It_map_d G j k f
  keep : ∀ i j r s (v w : Fin 8 → M.Domain), M.mem i j → Rd_entry_d i r H → Rd_entry_d j s H →
    Rt_tuple_d v r → Rt_tuple_d w s → ∀ a : Fin 6, M.MemberSubset (v (Fin.natAdd 2 a)) (w (Fin.natAdd 2 a))

/-- 取原递归图的实际值域。包含第 i 行的前缀来自第 i 项，共同后继取两个指标中较晚者。 -/
theorem Il_history_sequence_d.frames_l {H : M.Domain} (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H)
    (small : It_diagram_d I ω α T Q G) :
    ∃ C, (∀ r, M.mem r C ↔ ∃ i, Rd_entry_d i r H) ∧ Il_frames_d I ω α T C ∧
      ∀ s (v : Fin 8 → M.Domain), M.mem s C → Rt_tuple_d v s →
        (∀ i x, Rd_entry_d i x (v 2) ↔ M.mem i (v 0) ∧ Rd_entry_d i x Q) ∧
        ∀ i j f, It_map_d (v 3) i j f ↔ M.mem j (v 0) ∧ It_map_d G i j f := by
  obtain_dep ⟨C,range⟩ := ZF.exists_range_of_setFunction Z I seq.function seq.domain
  have read {i r : M.Domain} {v : Fin 8 → M.Domain} (ir : Rd_entry_d i r H) (code : Rt_tuple_d v r) :
      M.SuccessorOf (v 0) i ∧ Il_frame_d I ω α T v ∧
      (∀ j x, Rd_entry_d j x (v 2) ↔ M.mem j (v 0) ∧ Rd_entry_d j x Q) ∧
      ∀ j k f, It_map_d (v 3) j k f ↔ M.mem k (v 0) ∧ It_map_d G j k f := by
    obtain_dep ⟨w,hw,data⟩ := seq.rows i r ir
    exact rt_tuple_inj_l hw code ▸ data
  have frames : Il_frames_d I ω α T C := by
    refine ⟨?_,?_,?_⟩
    · intro r v hr code
      obtain_dep ⟨i,ir⟩ := (range r).mp hr
      exact (read ir code).2.1
    · intro i hi
      obtain_dep ⟨r,ir⟩ := (seq.domain i).mp hi
      obtain_dep ⟨v,code,len,_⟩ := seq.rows i r ir
      exact ⟨r,v,(range r).mpr ⟨i,ir⟩,code,len.predecessor_mem⟩
    · intro r s v w hr hs cr cs
      obtain_dep ⟨i,ir⟩ := (range r).mp hr
      obtain_dep ⟨j,js⟩ := (range s).mp hs
      rcases small.order.ordinal.wellOrder.linear.compare i ((seq.domain i).mpr ⟨r,ir⟩)
          j ((seq.domain j).mpr ⟨s,js⟩) with eq | ij | ji
      · have e := Z.1.eq_of_same_members i j eq
        subst j
        have e := seq.function.2 i r s ir js
        subst s
        have e := rt_tuple_inj_l cr cs
        subst w
        exact_pack ⟨r,v,hr,cr,fun _ _ h => h,fun _ _ h => h⟩
      · exact_pack ⟨s,w,hs,cs,seq.keep i j r s v w ij ir js cr cs,fun _ _ h => h⟩
      · exact_pack ⟨r,v,hr,cr,fun _ _ h => h,seq.keep j i s r w v ji js ir cs cr⟩
  exact ⟨C,range,frames,fun s v hs code => by
    obtain_dep ⟨i,ir⟩ := (range s).mp hs
    exact (read ir code).2.2⟩

end

/-- 在后继长度处读出递归图的末项。原序及小行两张表由外延性精确识别。 -/
theorem Il_history_sequence_d.last_l {ω α T Q G H ξ : M.Domain}
    (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H)
    (small : It_diagram_d I ω α T Q G) (hs : M.SuccessorOf α ξ) :
    ∃ r, ∃ v : Fin 8 → M.Domain, Rd_entry_d ξ r H ∧ Rt_tuple_d v r ∧
      v 0 = α ∧ v 1 = T ∧ v 2 = Q ∧ v 3 = G ∧ Il_frame_d I ω α T v ∧
      ∀ i s (u : Fin 8 → M.Domain), Rd_entry_d i s H → Rt_tuple_d u s →
        ∀ a : Fin 6, M.MemberSubset (u (Fin.natAdd 2 a)) (v (Fin.natAdd 2 a)) := by
  obtain_dep ⟨r,ir⟩ := (seq.domain ξ).mp hs.predecessor_mem
  obtain_dep ⟨v,code,len,frame,models,maps⟩ := seq.rows ξ r ir
  have e₀ : v 0 = α := Z.1.eq_of_same_members _ _ (fun i => (len i).trans (hs i).symm)
  have e₁ : v 1 = T := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 frame.small.order.relation small.order.relation
    (fun i j => (frame.order i j).trans ⟨And.left,fun a => ⟨a,e₀.symm ▸ (small.order.bound i j a).2⟩⟩)
  have e₂ : v 2 = Q := frame.small.model_function.1.eq_of_pairMember_iff Z.1 small.model_function.1 (fun i x =>
    (models i x).trans ⟨And.right,fun a => ⟨e₀.symm ▸ (small.model_domain i).mpr ⟨x,a⟩,a⟩⟩)
  have e₃ : v 3 = G := frame.small.map_function.1.eq_of_pairMember_iff Z.1 small.map_function.1 (fun p f => by
    constructor
    · intro pf
      obtain_dep ⟨i,j,pair⟩ := frame.small.order.relation p ((frame.small.map_domain p).mpr ⟨f,pf⟩)
      obtain_dep ⟨q,qr,qf⟩ := ((maps i j f).mp ⟨p,pair,pf⟩).2
      exact kpair_unique_l M Z.1 qr pair ▸ qf
    · intro pf
      have pt := (small.map_domain p).mpr ⟨f,pf⟩
      obtain_dep ⟨i,j,pair⟩ := small.order.relation p pt
      obtain_dep ⟨q,qr,qf⟩ := (maps i j f).mpr ⟨e₀.symm ▸ (small.order.bound i j ⟨p,pair,pt⟩).2,p,pair,pf⟩
      exact kpair_unique_l M Z.1 qr pair ▸ qf)
  refine_pack ⟨r,v,ir,code,e₀,e₁,e₂,e₃,frame,fun i s u is uc => ?_⟩
  rcases (hs i).mp ((seq.domain i).mpr ⟨s,is⟩) with hi | hi
  · exact seq.keep i ξ s r u v hi is ir uc code
  · have ei := Z.1.eq_of_same_members i ξ hi
    subst i
    have es := seq.function.2 ξ s r is ir
    subst s
    have eu := rt_tuple_inj_l uc code
    subst u
    exact fun _ _ h => h

/-- 同步坍塌的根图作为长度一的真实递归图。 -/
theorem il_history_root_l {ω d D V c N R m : M.Domain} (hw : M.IsOmega ω)
    (sub : Ssub_d I c d N R D V) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) :
    ∃ z r H, ∃ v : Fin 8 → M.Domain, (∀ x, ¬ M.mem x z) ∧ M.SuccessorOf (v 0) z ∧ Rt_tuple_d v r ∧
      Rd_entry_d z r H ∧ Il_frame_d I ω (v 0) (v 1) v ∧
      Il_history_sequence_d Z (ω := ω) (α := v 0) (T := v 1) (Q := v 2) (G := v 3) H ∧
      Rd_entry_d z d (v 2) ∧ Rd_entry_d z c (v 4) ∧ Rd_entry_d z m (v 6) ∧
      ∃ f, Rd_entry_d z f (v 7) ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem x D ∧ x = y := by
  obtain_dep ⟨z,α,T,Q,G,Q',G',A,F,f,hz,hs,small,large,pair,_,zd,zc,zm,zf,identity⟩ := il_pair_root_l Z hw sub hm cut
  let v : Fin 8 → M.Domain := fun i => [α,T,Q,G,Q',G',A,F].get i
  have frame : Il_frame_d I ω α T v := ⟨fun _ h => h,fun i j => ⟨fun h => ⟨h,(small.order.bound i j h).2⟩,And.left⟩,
    small,large,pair⟩
  obtain_dep ⟨r,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  obtain_dep ⟨C,hC⟩ := KP.exists_singleton (ZF.modelsKP Z) r
  obtain_dep ⟨H,fn,vals⟩ := ZF.exists_constantFunction Z I (source := α) ((hC r).mpr rfl)
  have one i (hi : M.mem i α) : i = z := ((hs i).mp hi).elim (fun h => (hz i h).elim) (Z.1.eq_of_same_members i z)
  refine_pack ⟨z,r,H,v,hz,hs,code,(vals z r).mpr ⟨hs.predecessor_mem,rfl⟩,frame,⟨fn.1,fn.2.1,?_,?_⟩,
    zd,zc,zm,f,zf,identity⟩
  · intro i s is
    obtain_dep ⟨hi,es⟩ := (vals i s).mp is
    have ei := one i hi
    subst i s
    exact_pack ⟨v,code,hs,frame,fun j x => ⟨fun h => ⟨(small.model_domain j).mpr ⟨x,h⟩,h⟩,And.right⟩,
      fun j k f => ⟨fun h => ⟨(small.order.bound j k (small.map_bound_l Z h)).2,h⟩,And.right⟩⟩
  · intro i j t s u w ij it js
    have ej := one j ((vals j s).mp js).1
    exact (hz i (ej ▸ ij)).elim

theorem Il_history_sequence_d.append_l {ω α T Q G H r : M.Domain}
    (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H) (oa : M.IsOrdinal α)
    {v : Fin 8 → M.Domain} (code : Rt_tuple_d v r) (hs : M.SuccessorOf (v 0) α)
    (frame : Il_frame_d I ω (v 0) (v 1) v)
    (oldcmp : ∀ i j, M.mem j α → (Rd_entry_d i j (v 1) ↔ Rd_entry_d i j T))
    (oldmodel : ∀ i x, M.mem i α → (Rd_entry_d i x (v 2) ↔ Rd_entry_d i x Q))
    (oldarrow : ∀ i j f, M.mem j α → (It_map_d (v 3) i j f ↔ It_map_d G i j f))
    (inc : ∀ i s (u : Fin 8 → M.Domain), Rd_entry_d i s H → Rt_tuple_d u s →
      ∀ a : Fin 6, M.MemberSubset (u (Fin.natAdd 2 a)) (v (Fin.natAdd 2 a))) :
    ∃ H', Il_history_sequence_d Z (ω := ω) (α := v 0) (T := v 1) (Q := v 2) (G := v 3) H' ∧
      ∀ i s, Rd_entry_d i s H' ↔ Rd_entry_d i s H ∨ i = α ∧ s = r := by
  obtain_dep ⟨H',sh,entries⟩ := Structure.IsSequenceOfLength.exists_append (value := r) (ZF.modelsKP Z) I
    ⟨oa,seq.function,seq.domain⟩ frame.small.order.ordinal hs
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have opt {i : M.Domain} (hi : M.mem i α) : M.mem i (v 0) := (hs i).mpr (.inl hi)
  refine ⟨H',⟨sh.2.1,sh.2.2,?_,?_⟩,entries⟩
  · intro i s is
    rcases (entries i s).mp is with is₀ | ⟨ei,es⟩
    · obtain_dep ⟨u,uc,hu,su,uq,ug⟩ := seq.rows i s is₀
      refine_pack ⟨u,uc,hu,⟨fun j hj => opt (su.length j hj),fun j k => ?_,su.small,su.large,su.pair⟩,?_,?_⟩
      · exact (su.order j k).trans (and_congr_left fun hk => (oldcmp j k (su.length k hk)).symm)
      · intro j x
        exact (uq j x).trans (and_congr_right fun hj => (oldmodel j x (su.length j hj)).symm)
      · intro j k f
        exact (ug j k f).trans (and_congr_right fun hk => (oldarrow j k f (su.length k hk)).symm)
    · subst i s
      refine_pack ⟨v,code,hs,frame,?_,?_⟩
      · intro i x
        exact ⟨fun ix => ⟨(frame.small.model_domain i).mpr ⟨x,ix⟩,ix⟩,And.right⟩
      · intro i j f
        exact ⟨fun g => ⟨(frame.small.order.bound i j (frame.small.map_bound_l Z g)).2,g⟩,And.right⟩
  · intro i j t s u w ij it js uc wc
    have oldI (hi : M.mem i α) : Rd_entry_d i t H := ((entries i t).mp it).elim id (fun h => (no (h.1 ▸ hi)).elim)
    rcases (entries j s).mp js with js₀ | ⟨ej,es⟩
    · have hj := (seq.domain j).mpr ⟨s,js₀⟩
      exact seq.keep i j t s u w ij (oldI (oa.transitive j hj i ij)) js₀ uc wc
    · subst j s
      have eq := rt_tuple_inj_l wc code
      subst w
      exact inc i t u (oldI ij) uc

/-- 从实际先前递归图生成并追加极限记录。旧递归项、输入小行和逐列单调性在新图中保持。 -/
theorem il_history_append_limit_l {ω α T Q G H c X R P : M.Domain}
    (hw : M.IsOmega ω) (hl : M.IsLimitOrdinal α) (small : It_diagram_d I ω α T Q G)
    (br : It_branch_d α T α) (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H)
    (cp : It_cone_d I ω α Q G c X R P) :
    ∃ H' r, ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) α ∧
      Il_frame_d I ω (v 0) (v 1) v ∧
      Il_history_sequence_d Z (ω := ω) (α := v 0) (T := v 1) (Q := v 2) (G := v 3) H' ∧
      (∀ i j, Rd_entry_d i j (v 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i α)) ∧
      (∀ i x, Rd_entry_d i x (v 2) ↔ Rd_entry_d i x Q ∨ i = α ∧ x = c) ∧
      (∃ e, ∀ i j f, It_map_d (v 3) i j f ↔ It_finish_d α G P e i j f) ∧
      (∀ i s, Rd_entry_d i s H' ↔ Rd_entry_d i s H ∨ i = α ∧ s = r) ∧
      ∃ d Y W, Rd_entry_d α d (v 4) ∧ Smdl_d I d Y W ∧
        ∀ y, M.mem y Y → ∃ i g x, M.mem i α ∧ It_map_d (v 5) i α g ∧ Rd_entry_d x y g := by
  obtain_dep ⟨C,range,fam,input⟩ := seq.frames_l Z small
  obtain_dep ⟨r,v,code,hs,frame,ord,models,⟨e,arrows⟩,inc,d,Y,W,P',m,D,e₀,S,f,ad,am,af,
    model,sub,cut,fb,fe,legs,cover,move⟩ := il_history_limit_l Z hw hl small br fam input cp
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have oldcmp {i j : M.Domain} (hj : M.mem j α) : Rd_entry_d i j (v 1) ↔ Rd_entry_d i j T :=
    (ord i j).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  have oldmodel {i x : M.Domain} (hi : M.mem i α) : Rd_entry_d i x (v 2) ↔ Rd_entry_d i x Q :=
    (models i x).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hi)).elim),Or.inl⟩
  have oldarrow {i j f : M.Domain} (hj : M.mem j α) : It_map_d (v 3) i j f ↔ It_map_d G i j f :=
    (arrows i j f).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  obtain_dep ⟨H',valid,entries⟩ := seq.append_l Z hl.1 code hs frame (fun _ _ => oldcmp) (fun _ _ => oldmodel)
    (fun _ _ _ => oldarrow) (fun i s u is code => inc s u ((range s).mpr ⟨i,is⟩) code)
  exact_pack ⟨H',r,v,code,hs,frame,valid,ord,models,⟨e,arrows⟩,entries,d,Y,W,ad,model,cover⟩

set_predicate Il_frame_native_d / il_frame_m (ω α T v:8) in M using Z satisfies il_frame_read_l :=
  ⟪v[0] ⊆ α ∧ (∀ i j, esp_entry(i,j,v[1]) ↔ esp_entry(i,j,T) ∧ j ∈ v[0]) ∧
    il_paired_diagram_read_l(ω,v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] ,v[6] ,v[7])⟫

theorem il_frame_sat_l {n} (ρ : Env M n) (ω α T : Term n) (v : Fin 8 → Term n) :
    Formula.satisfies ρ (il_frame_m ω α T v) ↔ Il_frame_d I (ω.eval ρ) (α.eval ρ) (T.eval ρ) (fun i => (v i).eval ρ) := by
  rw [il_frame_read_l Z (hE := Z.1)]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.length,h.order,h.small,h.large,h.pair⟩⟩

set_predicate Il_history_sequence_native_d / il_history_sequence_m (ω α T Q G H) in M using Z,I,Z.1 satisfies il_history_sequence_read_l :=
  ⟪esp_function(H) ∧ esp_domain(α,H) ∧
    (∀ i r, esp_entry(i,r,H) → ∃ v : 8, rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isSuccessor_iff(v[0] ,i) ∧
      il_frame_sat_l(ω,α,T,v) ∧
      (∀ j x, esp_entry(j,x,v[2]) ↔ j ∈ v[0] ∧ esp_entry(j,x,Q)) ∧
      (∀ j k f, It_map_d(v[3] ,j,k,f) ↔ k ∈ v[0] ∧ It_map_d(G,j,k,f))) ∧
    (∀ i j r s, i ∈ j → esp_entry(i,r,H) → esp_entry(j,s,H) → ∀ v : 8, ∀ w : 8,
      rt_tuple_sat_l(v,r) → rt_tuple_sat_l(w,s) → (⋀ᶠ a : 6, v[⌜Fin.natAdd 2 a⌝ₛ] ⊆ w[⌜Fin.natAdd 2 a⌝ₛ]))⟫

/-- 原背景的历史序列规格与原公式逐项等价，供超限递归的有效性判断使用。 -/
theorem il_history_sequence_sat_l {n} (ρ : Env M n) (ω α T Q G H : Term n) :
    Formula.satisfies ρ (il_history_sequence_m ω α T Q G H) ↔
      Il_history_sequence_d Z (ω := ω.eval ρ) (α := α.eval ρ) (T := T.eval ρ) (Q := Q.eval ρ) (G := G.eval ρ) (H.eval ρ) := by
  rw [il_history_sequence_read_l Z]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,fun i j r s v w ij ir js => d i j r s ij ir js v w⟩,
    fun h => ⟨h.function,h.domain,h.rows,fun i j r s ij ir js v w => h.keep i j r s v w ij ir js⟩⟩

end YesMetaZFC.SetTheory.Pmax
