import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupport
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubini
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 有限支撑的递增重编号与比较着色 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 按有限序数集的原成员关系重编号，元数是内部自然数。 -/
theorem nm_support_order_l {ω ℓ A : M.Domain} (hw : M.IsOmega ω) (ho : M.IsOrdinal ℓ)
    (small : Finite_d I ω A) (sub : M.MemberSubset A ℓ) :
    ∃ n e, M.mem n ω ∧ M.IsSetBijectionFromTo I e n A ∧ M.IsIncreasingOrdinalSequence I e n := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨R,n,rel,order,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I ho sub
  have ord := type.isOrdinal Z I order
  obtain_dep ⟨f,cl,range⟩ := type
  have ff : M.IsSetFunctionFromTo I f A n := ⟨cl.1,cl.2.1,fun a ha =>
    ((cl.2.1 a).mp ha).imp fun i h => ⟨(range i).mpr ⟨a,h⟩,h⟩⟩
  have fb : M.IsSetBijectionFromTo I f A n := ⟨⟨ff,cl.isSetInjective Z I order⟩,fun i hi =>
    ((range i).mp hi).imp fun a h => ⟨ff.input_mem_of_pairMember h,h⟩⟩
  obtain_dep ⟨e,bj,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I fb
  obtain_dep ⟨m,hm,j,jj⟩ := small
  have nω : M.mem n ω := by
    rcases ord.trichotomy Z.1 (hw.isOrdinal kp) (KP.difference_exists_d kp) (KP.intersection_exists_d kp n ω) with eq | lt | gt
    · exact (ZF.omega_not_le_finite_l I Z hw m hm
        (ZF.exists_compositionInjection Z I (Z.1.eq_of_same_members n ω eq ▸ bj.1) jj)).elim
    · exact lt
    · obtain_dep ⟨g,gg⟩ := ZF.exists_inclusionInjection Z I (ord.transitive ω gt)
      obtain_dep ⟨h,hh⟩ := ZF.exists_compositionInjection Z I bj.1 jj
      exact (ZF.omega_not_le_finite_l I Z hw m hm (ZF.exists_compositionInjection Z I gg hh)).elim
  exact ⟨n,e,nω,bj,⟨⟨⟨ord,bj.1.1.1,bj.1.1.2.1⟩,fun _ _ a ia =>
    ho.mem (sub a (bj.1.1.output_mem_of_pairMember ia))⟩,
    fun i _ j _ ij a b ia jb => ((rel a b).mp
      ((cl.relation_iff_mem Z I order ((inv i a).mp ia) ((inv j b).mp jb)).mpr ij)).2.2⟩⟩

/-- 任何原项的支撑都有模型内部的有限值域。 -/
theorem nm_term_support_l {ω ℓ G t f s : M.Domain} (hw : M.IsOmega ω)
    (term : Nm_term_d Z ω ℓ G t) (pair : KPair_d M t f s) :
    ∃ A, Finite_d I ω A ∧ M.MemberSubset A ℓ ∧ ∀ a, M.mem a A ↔ ∃ i, Rd_entry_d i a s := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨g,v,n,tv,_,hn,fn,_⟩ := term
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tv pair
  have nf := fn0_function_l kp fn
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I nf.1 nf.2.1
  have fA : M.IsSetFunctionFromTo I v n A := ⟨nf.1,nf.2.1,fun i hi =>
    (nf.2.2 i hi).imp fun a ha => ⟨(ran a).mpr ⟨i,ha.2⟩,ha.2⟩⟩
  exact ⟨A,ZF.finite_image_l I Z hw ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ fA
    (fun a ha => ((ran a).mp ha).elim fun i ia => ⟨i,nf.input_mem_of_pairMember ia,ia⟩),
    fun a ha => ((ran a).mp ha).elim fun _ ia => nf.output_mem_of_pairMember ia,ran⟩

theorem nm_inc_reflect_l {n e A i j a b : M.Domain} (ho : M.IsOrdinal A)
    (inc : M.IsIncreasingOrdinalSequence I e n) (hi : M.mem i n) (hj : M.mem j n)
    (hb : M.mem b A) (ia : Rd_entry_d i a e) (jb : Rd_entry_d j b e)
    (ab : M.mem a b) : M.mem i j := by
  let kp := ZF.modelsKP Z
  rcases inc.1.1.1.wellOrder.linear.compare i hi j hj with eq | lt | gt
  · have ei := Z.1.eq_of_same_members i j eq
    have ar := inc.1.1.2.1.2 i a b ia (ei.symm ▸ jb)
    exact (KP.mem_irrefl_d kp b (ar ▸ ab)).elim
  · exact lt
  · exact (KP.mem_irrefl_d kp b ((ho.mem hb).transitive a ab b (inc.2 j hj i hi gt b a jb ia))).elim

/-- 有限支撑的并可放入任一测度一集。这里保留全部坐标的原顺序。 -/
theorem nm_support_place_l {ω κ ℓ U A H : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (ho : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (small : Finite_d I ω A) (sub : M.MemberSubset A ℓ) (hH : M.mem H U) :
    ∃ p, M.IsSetFunctionFromTo I p A H ∧ Bl_place_d Z H p := by
  obtain_dep ⟨n,e,hn,eb,inc⟩ := nm_support_order_l Z hw ho small sub
  obtain_dep ⟨g,gb,gi⟩ := nm_large_enumeration_l I Z hκ measure.ultra measure.nonprincipal measure.complete hH
  obtain_dep ⟨r,rb,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I eb
  obtain_dep ⟨p,fp,read⟩ := ZF.exists_compositionFunction Z I
    (rb.1.1.mono_target_l I (hκ.transitive n (hκ.transitive ω wκ n hn))) gb.1.1
  refine ⟨p,fp,⟨A,fp⟩,?_⟩
  intro a b x y ab ax by₀
  obtain_dep ⟨_,i,ai,ix⟩ := (read a x).mp ax
  obtain_dep ⟨_,j,bj,jy⟩ := (read b y).mp by₀
  have ia := (inv a i).mp ai
  have jb := (inv b j).mp bj
  have ij := nm_inc_reflect_l Z ho inc (eb.1.1.input_mem_of_pairMember ia) (eb.1.1.input_mem_of_pairMember jb)
    (sub b (fp.input_mem_of_pairMember by₀)) ia jb ab
  exact gi.2 i (gb.1.1.input_mem_of_pairMember ix) j (gb.1.1.input_mem_of_pairMember jy) ij x y ix jy

set_predicate Nm_color_d / nm_color_m (κ A e L t u z) in M :=
  ⟪∃ p x y, esp_fn(A,κ,p) ∧ (∀ i a b, esp_entry(i,a,e) → (esp_entry(i,b,z) ↔ esp_entry(a,b,p))) ∧
    Nm_eval_d(p,t,x) ∧ Nm_eval_d(p,u,y) ∧ esp_entry(x,y,L)⟫

include Z in
theorem nm_color_exists_l {κ A e L t u S : M.Domain} :
    ∃ B, ∀ z, M.mem z B ↔ M.mem z S ∧ Nm_color_d κ A e L t u z := by
  let ρ : Env M 6 := ⟨fun i => [κ,A,e,L,t,u].get i,fun _ => κ⟩
  let φ : UnarySchema 6 := {code := closedₛ (nm_color_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest)}
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ S
  exact ⟨B,fun z => (sep z).trans (and_congr_right fun _ => readₛ nm_color_sat_l Z.1 ..)⟩

/-- 在公共支撑上改用有限递增枚举，得到原比较的实际二色集合。 -/
theorem nm_color_read_l {ω κ ℓ S G X n A e L t u p z : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u)
    (en : M.IsSetSurjectiveOnto I e n A)
    (fp : Fn0_d A κ p)
    (eq : ∀ i a b, Rd_entry_d i a e → (Rd_entry_d i b z ↔ Rd_entry_d a b p))
    (covers : ∀ t' f s, (t' = t ∨ t' = u) → KPair_d M t' f s →
      ∀ i a, Rd_entry_d i a s → M.mem a A)
    {x y : M.Domain} (ex : Nm_eval_d p t x) (ey : Nm_eval_d p u y) :
    Nm_color_d κ A e L t u z ↔ Rd_entry_d x y L := by
  refine ⟨?_,fun h => ⟨p,x,y,fp,eq,ex,ey,h⟩⟩
  rintro ⟨q,a,b,_,eq',ea,eb,ab⟩
  have old : ∀ t' f s, (t' = t ∨ t' = u) → KPair_d M t' f s →
      ∀ i c, Rd_entry_d i c s → ∀ d, Rd_entry_d c d q ↔ Rd_entry_d c d p := by
    intro t' f s h ts i c ic d
    obtain_dep ⟨j,_,jc⟩ := en c (covers t' f s h ts i c ic)
    exact (eq' j c d jc).symm.trans (eq j c d jc)
  have ⟨f,s,_,ts,_⟩ := ht
  have ⟨g,v,_,uv,_⟩ := hu
  have eqx := nm_eval_unique_l Z space funs ht (ea.change_l ts (old t f s (Or.inl rfl) ts)) ex
  have eqy := nm_eval_unique_l Z space funs hu (eb.change_l uv (old u g v (Or.inr rfl) uv)) ey
  exact eqx ▸ eqy ▸ ab

set_predicate Nm_compare_d / nm_compare_m (H t u L) in M using Z :=
  ⟪∃ f s g v, kpair0_sat_l(t,f,s) ∧ kpair0_sat_l(u,g,v) ∧ ∀ p,
    Bl_place_d(H,p) → Nm_cover_d(p,s) → Nm_cover_d(p,v) →
    ∀ x y, Nm_eval_d(p,t,x) → Nm_eval_d(p,u,y) → esp_entry(x,y,L)⟫

/-- 同一测度判定任意两个有限支撑项的实际二元关系。所得大集
同时控制所有覆盖两项支撑的递增赋值。 -/
theorem nm_support_decide_l {ω κ ℓ U S G X t u L : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u) :
    ∃ H f s g v, M.mem H U ∧ KPair_d M t f s ∧ KPair_d M u g v ∧
      (Nm_compare_d Z H t u L ∨ ∀ p, Bl_place_d Z H p → Nm_cover_d p s → Nm_cover_d p v → ∀ x y,
        Nm_eval_d p t x → Nm_eval_d p u y → ¬ Rd_entry_d x y L) := by
  let kp := ZF.modelsKP Z
  have ⟨f,s,_,ts,_⟩ := ht
  have ⟨g,v,_,uv,_⟩ := hu
  obtain_dep ⟨C,fc,cℓ,cs⟩ := nm_term_support_l Z hw ht ts
  obtain_dep ⟨D,fd,dℓ,ds⟩ := nm_term_support_l Z hw hu uv
  obtain_dep ⟨A,un⟩ := KP.exists_unionOfTwo kp C D
  obtain_dep ⟨n,e,hn,eb,inc⟩ := nm_support_order_l Z hw hℓ (ZF.finite_union_l I Z hw fc fd un)
    (fun a ha => ((un a).mp ha).elim (cℓ a) (dℓ a))
  obtain_dep ⟨B,color⟩ := nm_color_exists_l Z (κ := κ) (A := A) (e := e) (L := L) (t := t) (u := u) (S := S)
  have both : ∀ t' f' s', (t' = t ∨ t' = u) → KPair_d M t' f' s' →
      ∀ i a, Rd_entry_d i a s' → M.mem a A := by
    intro t' f' s' h p i a ia
    rcases h with rfl | rfl
    · exact (un a).mpr (Or.inl ((cs a).mpr ⟨i,(kpair_injective_l M p ts).2 ▸ ia⟩))
    · exact (un a).mpr (Or.inr ((ds a).mpr ⟨i,(kpair_injective_l M p uv).2 ▸ ia⟩))
  have probe {H p : M.Domain} (hH : M.mem H U) (pl : Bl_place_d Z H p)
      (cp : Nm_cover_d p s) (dp : Nm_cover_d p v) :
      ∃ z, Fn0_d n H z ∧ M.IsIncreasingOrdinalSequence I z n ∧
        ∀ x y, Nm_eval_d p t x → Nm_eval_d p u y → (M.mem z B ↔ Rd_entry_d x y L) := by
    obtain_dep ⟨⟨K,fp⟩,ip⟩ := pl
    have ak : M.MemberSubset A K := by
      intro a ha
      rcases (un a).mp ha with hc | hd
      · obtain_dep ⟨i,ia⟩ := (cs a).mp hc
        exact (cp i a ia).elim fun _ h => fp.input_mem_of_pairMember h
      · obtain_dep ⟨i,ia⟩ := (ds a).mp hd
        exact (dp i a ia).elim fun _ h => fp.input_mem_of_pairMember h
    obtain_dep ⟨q,cut⟩ := ZF.exists_restriction Z I p A
    have fq := cut.isSetFunctionFromTo fp ak
    obtain_dep ⟨z,fz,graph⟩ := ZF.exists_compositionFunction Z I eb.1.1 fq
    have hz : M.IsIncreasingOrdinalSequence I z n := by
      refine ⟨⟨⟨inc.1.1.1,fz.1,fz.2.1⟩,fun _ _ a ia =>
        hκ.mem (measure.ultra.1.1 H hH a (fz.output_mem_of_pairMember ia))⟩,?_⟩
      intro i hi j hj ij a b ia jb
      obtain_dep ⟨_,c,ic,ca⟩ := (graph i a).mp ia
      obtain_dep ⟨_,d,jd,db⟩ := (graph j b).mp jb
      exact ip c d a b (inc.2 i hi j hj ij c d ic jd) ((cut.2 c a).mp ca).2 ((cut.2 d b).mp db).2
    have eq i a b (ia : Rd_entry_d i a e) : Rd_entry_d i b z ↔ Rd_entry_d a b q := by
      refine (graph i b).trans ⟨?_,fun h => ⟨eb.1.1.input_mem_of_pairMember ia,a,ia,h⟩⟩
      rintro ⟨_,a',ia',ab⟩
      exact eb.1.1.1.2 i a' a ia' ia ▸ ab
    have zS := (space z).mpr ⟨n,hn,fz.mono_target_l I (measure.ultra.1.1 H hH)⟩
    refine ⟨z,fn0_of_function_l kp fz,hz,fun x y ex ey => (color z).trans ?_⟩
    have on d f w (hd : d = t ∨ d = u) (dw : KPair_d M d f w) i a (ia : Rd_entry_d i a w) b :
        Rd_entry_d a b p ↔ Rd_entry_d a b q := ⟨fun h => (cut.2 a b).mpr ⟨both d f w hd dw i a ia,h⟩,
          fun h => ((cut.2 a b).mp h).2⟩
    exact (and_iff_right zS).trans (nm_color_read_l Z space funs ht hu eb.2
      (fn0_of_function_l kp (fq.mono_target_l I (measure.ultra.1.1 H hH))) eq both
      (ex.change_l ts (on t f s (Or.inl rfl) ts)) (ey.change_l uv (on u g v (Or.inr rfl) uv)))
  obtain_dep ⟨H,hH,hom⟩ := mh_finite_l Z hw hκ measure.ultra measure.normal hn B
  refine_pack ⟨H,f,s,g,v,hH,ts,uv,?_⟩
  rcases hom with pos | neg
  · refine Or.inl ⟨f,s,g,v,ts,uv,fun p pl cp dp x y ex ey => ?_⟩
    obtain_dep ⟨z,fz,iz,read⟩ := probe hH pl cp dp
    exact (read x y ex ey).mp (pos z fz iz)
  · refine Or.inr (fun p pl cp dp x y ex ey xy => ?_)
    obtain_dep ⟨z,fz,iz,read⟩ := probe hH pl cp dp
    exact neg z fz iz ((read x y ex ey).mpr xy)

/-- 对任意给定的几个原项合并其内部有限支撑。 -/
theorem nm_term_scopes_l {ω ℓ G : M.Domain} (hw : M.IsOmega ω) {k : Nat} (t : Fin k → M.Domain)
    (term : ∀ i, Nm_term_d Z ω ℓ G (t i)) :
    ∃ A, Finite_d I ω A ∧ M.MemberSubset A ℓ ∧
      ∀ i f s, KPair_d M (t i) f s → ∀ j a, Rd_entry_d j a s → M.mem a A := by
  induction k with
  | zero =>
    obtain_dep ⟨A,empty,_⟩ := hw.1.1
    exact ⟨A,ZF.finite_empty_l I Z hw empty,fun a ha => (empty a ha).elim,fun i => i.elim0⟩
  | succ k ih =>
    obtain_dep ⟨B,fb,bℓ,br⟩ := ih (fun i => t i.succ) (fun i => term i.succ)
    obtain_dep ⟨f,s,_,ts,_⟩ := term 0
    obtain_dep ⟨C,fc,cℓ,cr⟩ := nm_term_support_l Z hw (term 0) ts
    obtain_dep ⟨A,hA⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B C
    refine ⟨A,ZF.finite_union_l I Z hw fb fc hA,fun a ha => ((hA a).mp ha).elim (bℓ a) (cℓ a),?_⟩
    refine Fin.cases ?_ (fun i g v tv j a ja => (hA a).mpr (Or.inl (br i g v tv j a ja)))
    intro g v tv j a ja
    exact (hA a).mpr (Or.inr ((cr a).mpr ⟨j,(kpair_injective_l M tv ts).2 ▸ ja⟩))

/-- 在同一测度一集内同时评价有限组原项。 -/
theorem nm_joint_eval_l {ω κ ℓ U S G X H : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (hH : M.mem H U)
    {k : Nat} (t : Fin k → M.Domain) (term : ∀ i, Nm_term_d Z ω ℓ G (t i)) :
    ∃ p, Bl_place_d Z H p ∧ (∀ i f s, KPair_d M (t i) f s → Nm_cover_d p s) ∧
      ∃ x : Fin k → M.Domain, ∀ i, M.mem (x i) X ∧ Nm_eval_d p (t i) (x i) := by
  obtain_dep ⟨A,fa,aℓ,scope⟩ := nm_term_scopes_l Z hw t term
  obtain_dep ⟨p,fp,place⟩ := nm_support_place_l Z hw wκ hκ hℓ measure fa aℓ hH
  have cover i f s (ts : KPair_d M (t i) f s) : Nm_cover_d p s := fun j a ja =>
    (fp.2.2 a (scope i f s ts j a ja)).imp fun _ h => h.2
  exact ⟨p,place,cover,Classical.axiomOfChoice fun i => nm_eval_l Z space funs (term i)
      (measure.ultra.1.1 H hH) fp (cover i)⟩

theorem Bl_place_d.mono_l {p H K : M.Domain} (h : Bl_place_d Z H p)
    (sub : M.MemberSubset H K) : Bl_place_d Z K p := by
  obtain_dep ⟨⟨A,fn⟩,inc⟩ := h
  exact ⟨⟨A,fn.mono_target_l I sub⟩,inc⟩

theorem Nm_compare_d.eval_l {p H t u L x y : M.Domain} (h : Nm_compare_d Z H t u L)
    (place : Bl_place_d Z H p)
    (left : ∀ f s, KPair_d M t f s → Nm_cover_d p s)
    (right : ∀ f s, KPair_d M u f s → Nm_cover_d p s)
    (ex : Nm_eval_d p t x) (ey : Nm_eval_d p u y) : Rd_entry_d x y L := by
  obtain_dep ⟨f,s,g,v,ts,uv,read⟩ := h
  exact read p place (left f s ts) (right g v uv) x y ex ey

end YesMetaZFC.SetTheory.LargeCardinal
