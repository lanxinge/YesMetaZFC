import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPowerSections
import YesMetaZFC.Model.SetTheory.ReducedPower.FullEmbedding

/-! # 有限支撑项在真实有限幂约化幂中的代表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在实际有限幂约化幂之间，按旧坐标取代表给出初等嵌入。 -/
theorem nm_component_elementary_l (hZFC : M.Models ZFC)
    {ω κ U m n a D E P Q V W X R s c d F G p q C N S T : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hm : M.mem m ω) (hn : M.mem n ω) (fa : Fn0_d m n a) (ia : M.IsIncreasingOrdinalSequence I a m)
    (hd : ∀ z, M.mem z D ↔ Fn0_d m κ z) (he : ∀ z, M.mem z E ↔ Fn0_d n κ z)
    (hp : M.IsPowerSetOf P D) (hq : M.IsPowerSetOf Q E)
    (v : Nm_power_d Z m D U V) (w : Nm_power_d Z n E U W) (source : Smdl_d I s X R)
    (ff : M.IsFunctionSpace I F D X) (fg : M.IsFunctionSpace I G E X)
    (old : Rp_model_d I D X V R c F p C S) (new : Rp_model_d I E X W R d G q N T) :
    ∃ t K j, (∀ z r, Rd_entry_d z r t ↔ M.mem z E ∧ Cp0_d m n κ a z r) ∧
      FilterZF.Push_d D E P Q V W t ∧ M.IsSetFunctionFromTo I K F G ∧
      (∀ f g, Rd_entry_d f g K ↔ M.mem f F ∧ Cp0_d E D X t f g) ∧
      Rp_lift_d I K p q j ∧ Smap_d I ω c d C N j := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨t,ft,table,push⟩ := nm_power_project_l Z hw hκ wκ measure hm hn fa ia hd he hp hq v w
  have u := nm_power_ultra_l Z hw hκ wκ measure hm hd v
  have u' := nm_power_ultra_l Z hw hκ wκ measure hn he w
  have fs f := (ff f).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have gs g := (fg g).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨K,fk,spec⟩ := cp0_projection_l kp ft fs gs
  have hk f g (h : Rd_entry_d f g K) := ((spec f g).mp h).2
  obtain_dep ⟨j,inj,lift,_⟩ := rp_full_projection_l I Z hp (FilterZF.maximal_relative_l kp u hp)
    (FilterZF.maximal_relative_l kp u' hq) push old new (fn0_function_l kp fk) hk
  exact_pack ⟨t,K,j,table,push,fn0_function_l kp fk,spec,lift,
    rp_full_embedding_l hZFC hw source hp u u' push old new (fun f => (fs f).mpr) (fun g => (gs g).mpr)
      (fn0_function_l kp fk) hk inj lift⟩

/-- 单坐标约化幂与以原正规测度取得的实际超幂同构；同构沿原代表图读取。 -/
theorem nm_component_one_l
    {ω κ U o n D P Q W X R c d F G p q C N S T : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ i, ¬ M.mem i o) (one : M.SuccessorOf n o) (hn : M.mem n ω)
    (hd : ∀ z, M.mem z D ↔ Fn0_d n κ z) (hp : M.IsPowerSetOf P κ) (hq : M.IsPowerSetOf Q D)
    (w : Nm_power_d Z n D U W) (ff : M.IsFunctionSpace I F κ X) (fg : M.IsFunctionSpace I G D X)
    (old : Rp_model_d I κ X U R c F p C S) (new : Rp_model_d I D X W R d G q N T) :
    ∃ t K j, (∀ z a, Rd_entry_d z a t ↔ M.mem z D ∧ Rd_entry_d o a z) ∧
      (∀ f g, Rd_entry_d f g K ↔ M.mem f F ∧ Cp0_d D κ X t f g) ∧
      Rp_lift_d I K p q j ∧ M.IsSetBijectionFromTo I j C N ∧ Smap_d I ω c d C N j ∧
      ∀ B E B' E', Rd_entry_d B B' j → Rd_entry_d E E' j → (Rd_entry_d B E S ↔ Rd_entry_d B' E' T) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨t,ft,table,push⟩ := nm_power_one_l Z hκ empty one measure.ultra hd hp hq w
  have u' := nm_power_ultra_l Z hw hκ wκ measure hn hd w
  have fs f := (ff f).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have gs g := (fg g).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨K,fk,spec⟩ := cp0_projection_l kp push.1 fs gs
  obtain_dep ⟨j,inj,lift,rel⟩ := rp_full_projection_l I Z hp (FilterZF.maximal_relative_l kp measure.ultra hp)
    (FilterZF.maximal_relative_l kp u' hq) push old new (fn0_function_l kp fk) (fun f g h => ((spec f g).mp h).2)
  obtain_dep ⟨r,fr,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I ft
  have all : M.IsSetSurjectiveOnto I j C N := by
    intro B hB
    obtain_dep ⟨g,gB⟩ := (new.map.range B).mp hB
    have hg := (gs g).mp (new.map.projection.input_mem_of_pairMember gB)
    obtain_dep ⟨f,comp⟩ := cp0_exists_l kp (fn0_of_function_l kp fr.1.1) hg
    have rep : Cp0_d D κ X t f g := ⟨hg,fun z hz => by
      obtain_dep ⟨a,ha,za⟩ := push.1.2.1 z hz
      obtain_dep ⟨x,hx,zx⟩ := hg.2.1 z hz
      exact ⟨a,ha,x,hx,za,(comp.value_l (fn0_of_function_l kp fr.1.1) hg ((inv a z).mpr za)).mpr zx,zx⟩⟩
    obtain_dep ⟨A,hA,fA⟩ := old.map.projection.2.2 f ((fs f).mpr comp.1)
    exact ⟨A,hA,lift f g A B ((spec f g).mpr ⟨(fs f).mpr comp.1,rep⟩) fA gB⟩
  exact_pack ⟨t,K,j,table,spec,lift,⟨inj,all⟩,smap_of_iso_l I Z hw old.code new.code ⟨inj,all⟩ rel,rel⟩

set_predicate Nm_component_d / nm_component_m (κ A e t z x) in M :=
  ⟪∃ p, esp_fn(A,κ,p) ∧ (∀ i a b, esp_entry(i,a,e) → (esp_entry(i,b,z) ↔ esp_entry(a,b,p))) ∧ Nm_eval_d(p,t,x)⟫

/-- 原项在任意覆盖它的递增坐标图上有唯一的全函数代表。 -/
theorem nm_component_rep_l {ω κ ℓ S G X A n e D t : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (ht : Nm_term_d Z ω ℓ G t)
    (index : M.IsSetBijectionFromTo I e n A) (full : ∀ z, M.mem z D ↔ Fn0_d n κ z)
    (covers : ∀ f s, KPair_d M t f s → ∀ i a, Rd_entry_d i a s → M.mem a A) :
    ∃ f, M.IsSetFunctionFromTo I f D X ∧
      ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ A e t z x := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨q,qb,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I index
  let ρ : Env M 4 := ⟨fun i => [κ,A,e,t].get i,fun _ => κ⟩
  let φ : BinarySchema 4 := {code := closedₛ (nm_component_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)}
  have sat z x : φ.denote ρ z x ↔ Nm_component_d κ A e t z x := readₛ nm_component_sat_l Z.1 ..
  obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := X) (by
    intro z hz
    obtain_dep ⟨p,fp,read⟩ := ZF.exists_compositionFunction Z I qb.1.1 (fn0_function_l kp ((full z).mp hz))
    have pair i a b (ia : Rd_entry_d i a e) : Rd_entry_d i b z ↔ Rd_entry_d a b p := by
      refine ⟨fun ib => (read a b).mpr ⟨index.1.1.output_mem_of_pairMember ia,i,(inv a i).mpr ia,ib⟩,?_⟩
      intro ab
      obtain_dep ⟨_,j,aj,jb⟩ := (read a b).mp ab
      exact index.1.2 j i a ((inv a j).mp aj) ia ▸ jb
    obtain_dep ⟨x,_,eval⟩ := nm_eval_l Z space funs ht (fun _ h => h) fp (fun g s ts i a ia =>
      (fp.2.2 a (covers g s ts i a ia)).imp fun _ h => h.2)
    exact ⟨x,(sat z x).mpr ⟨p,fn0_of_function_l kp fp,pair,eval⟩⟩) (by
    intro z hz x y hx hy
    obtain_dep ⟨p,_,read,ex⟩ := (sat z x).mp hx
    obtain_dep ⟨r,_,read',ey⟩ := (sat z y).mp hy
    have ⟨g,s,_,ts,_⟩ := ht
    refine nm_eval_unique_l Z space funs ht (ex.change_l ts ?_) ey
    intro i a ia b
    obtain_dep ⟨j,_,ja⟩ := index.2 a (covers g s ts i a ia)
    exact (read j a b ja).symm.trans (read' j a b ja)) (by
    intro z x hz hx
    exact nm_eval_mem_l Z funs ht ((sat z x).mp hx).choose_spec.2.2)
  exact ⟨f,ff,fun z x => (graph z x).trans (and_congr_right fun _ => sat z x)⟩

/-- 放大支撑时，旧项在新坐标图上的代表就是旧代表沿实际坐标投影的复合。 -/
theorem nm_component_project_rep_l
    {ω κ ℓ S G X A B m n a e e' D E t u f g : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (ht : Nm_term_d Z ω ℓ G t)
    (ae : M.IsSetBijectionFromTo I e m A) (be : M.IsSetBijectionFromTo I e' n B) (fa : Fn0_d m n a)
    (bℓ : M.MemberSubset B ℓ) (labels : Cp0_d m n ℓ a e' e)
    (he : ∀ r, M.mem r E ↔ Fn0_d n κ r)
    (fu : Fn0_d E D u) (tab : ∀ z r, Rd_entry_d z r u → Cp0_d m n κ a z r)
    (covers : ∀ f s, KPair_d M t f s → ∀ i x, Rd_entry_d i x s → M.mem x A)
    (ff : Fn0_d D X f) (comp : Cp0_d E D X u f g)
    (old : ∀ r x, Rd_entry_d r x f ↔ M.mem r D ∧ Nm_component_d κ A e t r x) :
    ∀ z x, Rd_entry_d z x g ↔ M.mem z E ∧ Nm_component_d κ B e' t z x := by
  let kp := ZF.modelsKP Z
  have fb := fn0_of_function_l kp (be.1.1.mono_target_l I bℓ)
  intro z x
  have agree {r p q : M.Domain} (zr : Rd_entry_d z r u)
      (fp : ∀ i a b, Rd_entry_d i a e → (Rd_entry_d i b r ↔ Rd_entry_d a b p))
      (fq : ∀ i a b, Rd_entry_d i a e' → (Rd_entry_d i b z ↔ Rd_entry_d a b q))
      {f s} (ts : KPair_d M t f s) i c (ic : Rd_entry_d i c s) b :
      Rd_entry_d c b p ↔ Rd_entry_d c b q := by
    obtain_dep ⟨j,_,jc⟩ := ae.2 c (covers f s ts i c ic)
    obtain_dep ⟨k,_,jk⟩ := fa.2.1 j (ae.1.1.input_mem_of_pairMember jc)
    have kc := (labels.value_l fa fb jk).mp jc
    exact (fp j c b jc).symm.trans (((tab z r zr).value_l fa ((he z).mp (fu.bound_l zr).1) jk).trans (fq k c b kc))
  have result {r y} (zr : Rd_entry_d z r u)
      (old : Nm_component_d κ A e t r y) (new : Nm_component_d κ B e' t z x) : y = x := by
    obtain_dep ⟨p,_,fp,yp⟩ := old
    obtain_dep ⟨q,_,fq,xq⟩ := new
    have ⟨f,s,_,ts,_⟩ := ht
    exact nm_eval_unique_l Z space funs ht (yp.change_l ts (agree zr fp fq ts)) xq
  -- 由新坐标图的实际双射构造代表，用唯一性识别复合图。
  have forward {r q y} (zr : Rd_entry_d z r u)
      (read : ∀ i a b, Rd_entry_d i a e' → (Rd_entry_d i b z ↔ Rd_entry_d a b q))
      (old : Nm_component_d κ A e t r y) : Nm_eval_d q t y := by
    obtain_dep ⟨p,_,fp,yp⟩ := old
    obtain_dep ⟨f,s,_,ts,_⟩ := ht
    exact yp.change_l ts (agree zr fp read ts)
  constructor
  · intro zx
    obtain_dep ⟨r,zr,rx⟩ := (comp.entry_l fu ff).mp zx
    have hz := (fu.bound_l zr).1
    obtain_dep ⟨h,ih,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I be
    obtain_dep ⟨q,fq,read⟩ := ZF.exists_compositionFunction Z I ih.1.1 (fn0_function_l kp ((he z).mp hz))
    have table i a b (ia : Rd_entry_d i a e') : Rd_entry_d i b z ↔ Rd_entry_d a b q := by
      refine ⟨fun ib => (read a b).mpr ⟨be.1.1.output_mem_of_pairMember ia,i,(inv a i).mpr ia,ib⟩,?_⟩
      intro ab
      obtain_dep ⟨_,j,aj,jb⟩ := (read a b).mp ab
      exact be.1.2 j i a ((inv a j).mp aj) ia ▸ jb
    exact ⟨hz,q,fn0_of_function_l kp fq,table,forward zr table ((old r x).mp rx).2⟩
  · rintro ⟨hz,h⟩
    obtain_dep ⟨r,hr,zr⟩ := fu.2.1 z hz
    obtain_dep ⟨y,_,ry⟩ := ff.2.1 r hr
    exact (comp.value_l fu ff zr).mpr (result zr ((old r y).mp ry).2 h ▸ ry)

/-- 有限支撑比较与真实有限幂超滤下的逐点关系等价。这里的 f、g 是
同一公共支撑上构造的全函数图，适用于约化幂已有的核与成员读取。 -/
theorem nm_component_rel_l {ω κ ℓ U S G X A e n D W t u f g L : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u) (hn : M.mem n ω)
    (ae : M.IsSetBijectionFromTo I e n A) (ei : M.IsIncreasingOrdinalSequence I e n)
    (aℓ : M.MemberSubset A ℓ)
    (covers : ∀ d f s, (d = t ∨ d = u) → KPair_d M d f s → ∀ i a, Rd_entry_d i a s → M.mem a A)
    (full : ∀ z, M.mem z D ↔ Fn0_d n κ z) (pow : Nm_power_d Z n D U W)
    (ff : M.IsSetFunctionFromTo I f D X) (fg : M.IsSetFunctionFromTo I g D X)
    (ft : ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ A e t z x)
    (gu : ∀ z x, Rd_entry_d z x g ↔ M.mem z D ∧ Nm_component_d κ A e u z x) :
    Rp_rel_d I X W L f g ↔ Nm_cmp_d Z U L t u := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨B,color⟩ := nm_color_exists_l Z (κ := κ) (A := A) (e := e) (L := L) (t := t) (u := u) (S := S)
  have read {z x y} (zx : Rd_entry_d z x f) (zy : Rd_entry_d z y g) : M.mem z B ↔ Rd_entry_d x y L := by
    obtain_dep ⟨hz,p,fp,table,ev⟩ := (ft z x).mp zx
    obtain_dep ⟨_,q,_,table',ev'⟩ := (gu z y).mp zy
    have ⟨k,s,_,us,_⟩ := hu
    have same : Nm_eval_d p u y := ev'.change_l us (fun i a ia b => by
      obtain_dep ⟨c,_,ca⟩ := ae.2 a (covers u k s (Or.inr rfl) us i a ia)
      exact (table' c a b ca).symm.trans (table c a b ca))
    have zS := (space z).mpr ⟨n,hn,fn0_function_l kp ((full z).mp hz)⟩
    exact (color z).trans ((and_iff_right zS).trans
      (nm_color_read_l Z space funs ht hu ae.2 fp table covers ev same))
  refine Iff.trans ?_ (nm_cmp_color_l Z hw hκ wκ hℓ measure space funs ht hu hn ae ei aℓ covers color).symm
  constructor
  · rintro ⟨J,hJ,rel⟩
    obtain_dep ⟨jd,H,hH,pos⟩ := (pow J).mp hJ
    refine ⟨H,hH,fun z fz zi => ?_⟩
    obtain_dep ⟨x,_,y,_,zx,zy,xy⟩ := rel z (pos z fz zi)
    exact (read zx zy).mpr xy
  · rintro ⟨H,hH,pos⟩
    obtain_dep ⟨J,hJ⟩ := KP.intersection_exists_d kp D B
    have wJ := (pow J).mpr ⟨fun z hz => ((hJ z).mp hz).1,H,hH,fun z fz zi => (hJ z).mpr
      ⟨(full z).mpr (fz.mono_target_l (measure.ultra.1.1 H hH)),pos z fz zi⟩⟩
    refine ⟨J,wJ,fun z hz => ?_⟩
    obtain_dep ⟨zd,zb⟩ := (hJ z).mp hz
    obtain_dep ⟨x,hx,zx⟩ := ff.2.2 z zd
    obtain_dep ⟨y,hy,zy⟩ := fg.2.2 z zd
    exact_pack ⟨x,hx,y,hy,zx,zy,(read zx zy).mp zb⟩

/-- 有限幂上的任一实际函数可回收成一个原项，支撑恰为指定枚举。 -/
theorem nm_component_term_l {ω κ ℓ S G X A n e D f b : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (hb : M.mem b X)
    (hn : M.mem n ω) (index : M.IsSetBijectionFromTo I e n A)
    (inc : M.IsIncreasingOrdinalSequence I e n) (aℓ : M.MemberSubset A ℓ)
    (full : ∀ z, M.mem z D ↔ Fn0_d n κ z) (ff : M.IsSetFunctionFromTo I f D X) :
    ∃ t g, Nm_term_d Z ω ℓ G t ∧ KPair_d M t g e ∧
      ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ A e t z x := by
  let kp := ZF.modelsKP Z
  have ds z (hz : M.mem z D) := (space z).mpr ⟨n,hn,fn0_function_l kp ((full z).mp hz)⟩
  let ρ : Env M 3 := ⟨fun i => [D,f,b].get i,fun _ => b⟩
  let φ : BinarySchema 3 := {code := closedₛ (.disj (rd_entry0_m (.bound 1) .newest (.bound 3))
    (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 4))))}
  have sat z x : φ.denote ρ z x ↔ Rd_entry_d z x f ∨ (¬ M.mem z D ∧ x = b) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g,gg,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := S) (target := X) (by
    intro z _
    classical
    by_cases hz : M.mem z D
    · obtain_dep ⟨x,_,zx⟩ := ff.2.2 z hz
      exact ⟨x,(sat z x).mpr (Or.inl zx)⟩
    · exact ⟨b,(sat z b).mpr (Or.inr ⟨hz,rfl⟩)⟩) (by
    intro z _ x y hx hy
    rcases (sat z x).mp hx with hx | hx <;> rcases (sat z y).mp hy with hy | hy
    · exact ff.1.2 z x y hx hy
    · exact (hy.1 (ff.input_mem_of_pairMember hx)).elim
    · exact (hx.1 (ff.input_mem_of_pairMember hy)).elim
    · exact hx.2.trans hy.2.symm) (by
    intro z x _ hx
    rcases (sat z x).mp hx with hx | hx
    · exact ff.output_mem_of_pairMember hx
    · exact hx.2.symm ▸ hb)
  obtain_dep ⟨t,te⟩ := (I).total g e
  have term : Nm_term_d Z ω ℓ G t :=
    ⟨g,e,n,te,(funs g).mpr gg,hn,fn0_of_function_l kp (index.1.1.mono_target_l I aℓ),inc⟩
  obtain_dep ⟨r,rr,proj⟩ := nm_component_rep_l Z space funs term index full
    (fun h s ts i a ia => index.1.1.output_mem_of_pairMember ((kpair_injective_l M ts te).2 ▸ ia))
  have forward z x (zx : Rd_entry_d z x r) : Rd_entry_d z x f := by
    obtain_dep ⟨hz,p,fp,pair,h,s,w,ts,wx,spec⟩ := (proj z x).mp zx
    obtain_dep ⟨eh,es⟩ := kpair_injective_l M ts te
    subst h s
    obtain_dep ⟨_,_,fw⟩ := (space w).mp (gg.input_mem_of_pairMember wx)
    have zf := fn0_function_l kp ((full z).mp hz)
    have zw := zf.1.1.eq_of_pairMember_iff Z.1 fw.1.1 (fun i y => by
      refine ⟨?_,?_⟩
      · intro iy
        obtain_dep ⟨a,_,ia⟩ := index.1.1.2.2 i (zf.input_mem_of_pairMember iy)
        exact (spec i y).mpr ⟨a,ia,(pair i a y ia).mp iy⟩
      · rintro h
        obtain_dep ⟨a,ia,ay⟩ := (spec i y).mp h
        exact (pair i a y ia).mpr ay)
    subst w
    exact ((sat z x).mp ((graph z x).mp wx).2).elim id (fun h => (h.1 hz).elim)
  have eq : r = f := by
    apply rr.1.1.eq_of_pairMember_iff Z.1 ff.1.1
    intro z x
    refine ⟨forward z x,?_⟩
    intro zx
    obtain_dep ⟨y,_,zy⟩ := rr.2.2 z (ff.input_mem_of_pairMember zx)
    exact ff.1.2 z y x (forward z y zy) zx ▸ zy
  exact ⟨t,g,term,te,eq ▸ proj⟩

set_predicate Nm_supported_d / nm_supported_m (A t) in M :=
  ⟪∃ f s, kpair0_sat_l(t,f,s) ∧ ∀ i a, esp_entry(i,a,s) → a ∈ A⟫

set_predicate Nm_component_graph_d / nm_component_graph_m (κ A e D r q b c) in M :=
  ⟪∃ f t, esp_entry(f,b,r) ∧ esp_entry(t,c,q) ∧ Nm_supported_d(A,t) ∧
    ∀ z x, esp_entry(z,x,f) ↔ z ∈ D ∧ Nm_component_d(κ,A,e,t,z,x)⟫

/-- 每个实际有限幂约化幂都嵌入同一原商。像恰为在给定有限支撑上
已有代表的类；成员和相等由同一个投影读出。 -/
theorem nm_component_embedding_l
    {ω κ ℓ U S B X A e n D W Z₀ H R E q C T L c₀ F p C₀ T₀ b : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I B S X)
    (hn : M.mem n ω) (ae : M.IsSetBijectionFromTo I e n A) (ei : M.IsIncreasingOrdinalSequence I e n)
    (aℓ : M.MemberSubset A ℓ) (full : ∀ z, M.mem z D ↔ Fn0_d n κ z) (pow : Nm_power_d Z n D U W)
    (hb : M.mem b X) (ff : M.IsFunctionSpace I F D X) (model : Rp_model_d I D X W L c₀ F p C₀ T₀)
    (terms : ∀ t, M.mem t H ↔ Nm_term_d Z ω ℓ B t)
    (edge : ∀ s t, Rd_entry_d s t R ↔ M.mem s H ∧ M.mem t H ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    (diag : ∀ x y, Rd_entry_d x y Z₀ ↔ M.mem x X ∧ x = y)
    (eqv : ∀ s t, Rd_entry_d s t E ↔ M.mem s H ∧ M.mem t H ∧ Nm_cmp_d Z U Z₀ s t)
    (mem : ∀ x y, Rd_entry_d x y L ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (quot : Nm_quotient_d Z H R E q C T) :
    ∃ j, M.IsSetInjectionFromTo I j C₀ C ∧
      (∀ a c, Rd_entry_d a c j ↔ Nm_component_graph_d κ A e D p q a c) ∧
      (∀ a b c d, Rd_entry_d a c j → Rd_entry_d b d j → (Rd_entry_d a b T₀ ↔ Rd_entry_d c d T)) ∧
      ∀ c, (∃ a, Rd_entry_d a c j) ↔ ∃ t, Rd_entry_d t c q ∧ Nm_supported_d A t := by
  let kp := ZF.modelsKP Z
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn full pow
  let ρ : Env M 6 := ⟨fun i => [κ,A,e,D,p,q].get i,fun _ => κ⟩
  let φ : BinarySchema 6 := {code := closedₛ (nm_component_graph_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 1) .newest)}
  have sat a c : φ.denote ρ a c ↔ Nm_component_graph_d κ A e D p q a c := readₛ nm_component_graph_sat_l Z.1 ..
  have cover {t g s : M.Domain} (h : Nm_supported_d A t) (p : KPair_d M t g s) i a (ia : Rd_entry_d i a s) : M.mem a A := by
    obtain_dep ⟨f,r,tr,h⟩ := h
    exact h i a ((kpair_injective_l M p tr).2 ▸ ia)
  have comp {s t f g a b c d N : M.Domain} (fa : Rd_entry_d f a p) (gb : Rd_entry_d g b p)
      (sc : Rd_entry_d s c q) (td : Rd_entry_d t d q) (hs : Nm_supported_d A s) (ht : Nm_supported_d A t)
      (fs : ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ A e s z x)
      (gt : ∀ z x, Rd_entry_d z x g ↔ M.mem z D ∧ Nm_component_d κ A e t z x) :
      Rp_rel_d I X W N f g ↔ Nm_cmp_d Z U N s t :=
    nm_component_rel_l Z hw hκ wκ hℓ measure space funs
      ((terms s).mp (quot.projection.function.bound_l sc).1) ((terms t).mp (quot.projection.function.bound_l td).1)
      hn ae ei aℓ (fun w h v eq pp i a ia => by
        rcases eq with rfl | rfl
        · exact cover hs pp i a ia
        · exact cover ht pp i a ia) full pow
      ((ff f).mp (model.map.projection.input_mem_of_pairMember fa))
      ((ff g).mp (model.map.projection.input_mem_of_pairMember gb)) fs gt
  have equal {s t f g a b c d : M.Domain} (fa : Rd_entry_d f a p) (gb : Rd_entry_d g b p)
      (sc : Rd_entry_d s c q) (td : Rd_entry_d t d q) (hs : Nm_supported_d A s) (ht : Nm_supported_d A t)
      (fs : ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ A e s z x)
      (gt : ∀ z x, Rd_entry_d z x g ↔ M.mem z D ∧ Nm_component_d κ A e t z x) : a = b ↔ c = d := by
    refine (rp_kernel_l I Z.1 ultra.1.base_l model.map fa gb).trans (Iff.trans ?_
      ((comp fa gb sc td hs ht fs gt (N := Z₀)).trans ?_))
    · constructor
      · rintro ⟨J,hJ,read⟩
        exact ⟨J,hJ,fun z hz => by
          obtain_dep ⟨x,hx,zf,zg⟩ := read z hz
          exact ⟨x,hx,x,hx,zf,zg,(diag x x).mpr ⟨hx,rfl⟩⟩⟩
      · rintro ⟨J,hJ,read⟩
        exact ⟨J,hJ,fun z hz => by
          obtain_dep ⟨x,hx,y,hy,zf,zg,xy⟩ := read z hz
          exact ⟨x,hx,zf,((diag x y).mp xy).2.symm ▸ zg⟩⟩
    · exact ⟨fun h => (quot.projection.kernel_l Z.1 quot.equal sc td).mpr
        ((eqv s t).mpr ⟨(quot.projection.function.bound_l sc).1,(quot.projection.function.bound_l td).1,h⟩),
        fun eq => ((eqv s t).mp ((quot.projection.kernel_l Z.1 quot.equal sc td).mp eq)).2.2⟩
  obtain_dep ⟨j,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C₀) (target := C) (by
    intro a ha
    obtain_dep ⟨f,fa⟩ := (model.map.range a).mp ha
    obtain_dep ⟨t,g,ht,tg,read⟩ := nm_component_term_l Z space funs hb hn ae ei aℓ full
      ((ff f).mp (model.map.projection.input_mem_of_pairMember fa))
    obtain_dep ⟨c,_,tc⟩ := quot.projection.function.2.1 t ((terms t).mpr ht)
    exact ⟨c,(sat a c).mpr ⟨f,t,fa,tc,⟨g,e,tg,fun _ _ ia => ae.1.1.output_mem_of_pairMember ia⟩,read⟩⟩) (by
    intro a _ c d hc hd
    obtain_dep ⟨f,s,fa,sc,hs,fs⟩ := (sat a c).mp hc
    obtain_dep ⟨g,t,ga,td,ht,gt⟩ := (sat a d).mp hd
    exact (equal fa ga sc td hs ht fs gt).mp rfl) (by
    intro a c _ hc
    exact (quot.projection.function.bound_l ((sat a c).mp hc).choose_spec.choose_spec.2.1).2)
  have values a c : Rd_entry_d a c j ↔ Nm_component_graph_d κ A e D p q a c :=
    (graph a c).trans ⟨fun h => (sat a c).mp h.2,fun h =>
      ⟨model.map.projection.output_mem_of_pairMember h.choose_spec.choose_spec.1,(sat a c).mpr h⟩⟩
  refine ⟨j,⟨fn,?_⟩,values,?_,?_⟩
  · intro a b c ac bc
    obtain_dep ⟨f,s,fa,sc,hs,fs⟩ := (values a c).mp ac
    obtain_dep ⟨g,t,gb,tc,ht,gt⟩ := (values b c).mp bc
    exact (equal fa gb sc tc hs ht fs gt).mpr rfl
  · intro a b c d ac bd
    obtain_dep ⟨f,s,fa,sc,hs,fs⟩ := (values a c).mp ac
    obtain_dep ⟨g,t,gb,td,ht,gt⟩ := (values b d).mp bd
    refine (model.relation f g a b fa gb).trans ((comp fa gb sc td hs ht fs gt).trans
      (Iff.trans ?_ (quot.membership s t c d sc td).symm))
    have sA := (quot.projection.function.bound_l sc).1
    have tA := (quot.projection.function.bound_l td).1
    refine ⟨?_,?_⟩
    · rintro ⟨K,hK,f,v,g,w,sv,tw,read⟩
      exact (edge s t).mpr ⟨sA,tA,K,hK,f,v,g,w,sv,tw,
        fun p pl cs ct x y ex ey => ((mem x y).mp (read p pl cs ct x y ex ey)).2.2⟩
    · intro st
      obtain_dep ⟨_,_,K,hK,f,v,g,w,sv,tw,read⟩ := (edge s t).mp st
      exact_pack ⟨K,hK,f,v,g,w,sv,tw,fun p pl cs ct x y ex ey => (mem x y).mpr
        ⟨nm_eval_mem_l Z funs ((terms s).mp sA) ex,nm_eval_mem_l Z funs ((terms t).mp tA) ey,
          read p pl cs ct x y ex ey⟩⟩
  · intro c
    refine ⟨fun ⟨a,ac⟩ => by
      obtain_dep ⟨f,t,fa,tc,ht,ft⟩ := (values a c).mp ac
      exact ⟨t,tc,ht⟩,?_⟩
    rintro ⟨t,tc,ht⟩
    obtain_dep ⟨f,hf,rf⟩ := nm_component_rep_l Z space funs ((terms t).mp (quot.projection.function.bound_l tc).1)
      ae full (fun _ _ ts => cover ht ts)
    obtain_dep ⟨a,_,fa⟩ := model.map.projection.2.2 f ((ff f).mpr hf)
    exact ⟨a,(values a c).mpr ⟨f,t,fa,tc,ht,rf⟩⟩

/-- 支撑包含给出实际初等过渡；送入同一原商时，直接取类与先扩大支撑再取类相同。 -/
theorem nm_component_transition_l (hZFC : M.Models ZFC)
    {ω κ ℓ U m n A B e e' D E P Q V W X R s c d F G p q C N S T S₀ H Z₀ r K j₀ j₁ : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hm : M.mem m ω) (hn : M.mem n ω) (hℓ : M.IsOrdinal ℓ)
    (ae : M.IsSetBijectionFromTo I e m A) (be : M.IsSetBijectionFromTo I e' n B)
    (ie : M.IsIncreasingOrdinalSequence I e m) (ib : M.IsIncreasingOrdinalSequence I e' n)
    (ab : M.MemberSubset A B) (bℓ : M.MemberSubset B ℓ)
    (hd : ∀ z, M.mem z D ↔ Fn0_d m κ z) (he : ∀ z, M.mem z E ↔ Fn0_d n κ z)
    (hp : M.IsPowerSetOf P D) (hq : M.IsPowerSetOf Q E)
    (v : Nm_power_d Z m D U V) (w : Nm_power_d Z n E U W) (source : Smdl_d I s X R)
    (ff : M.IsFunctionSpace I F D X) (fg : M.IsFunctionSpace I G E X)
    (old : Rp_model_d I D X V R c F p C S) (new : Rp_model_d I E X W R d G q N T)
    (space : Fseq_space_d I ω κ S₀) (funs : M.IsFunctionSpace I H S₀ X)
    (terms : ∀ t, M.mem t Z₀ ↔ Nm_term_d Z ω ℓ H t) (qr : Fn0_d Z₀ K r)
    (oldChart : ∀ a x, Rd_entry_d a x j₀ ↔ Nm_component_graph_d κ A e D p r a x)
    (newChart : ∀ b x, Rd_entry_d b x j₁ ↔ Nm_component_graph_d κ B e' E q r b x)
    (fv : M.IsSetFunction I j₁) :
    ∃ j, Smap_d I ω c d C N j ∧
      ∀ a b x y, Rd_entry_d a b j → Rd_entry_d a x j₀ → Rd_entry_d b y j₁ → x = y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨i,bi,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I be
  obtain_dep ⟨a,af,ca⟩ := ZF.exists_compositionFunction Z I (ae.1.1.mono_target_l I ab) bi.1.1
  have old_label m n (mn : Rd_entry_d m n a) : ∃ x, Rd_entry_d m x e ∧ Rd_entry_d n x e' := by
    obtain_dep ⟨_,x,mx,xn⟩ := (ca m n).mp mn
    exact ⟨x,mx,(inv x n).mp xn⟩
  have ia : M.IsIncreasingOrdinalSequence I a m := ⟨⟨⟨ie.1.1.1,af.1,af.2.1⟩,
    fun _ _ _ mn => ib.1.1.1.mem (af.output_mem_of_pairMember mn)⟩,fun i hi j hj ij x y ix jy => by
      obtain_dep ⟨u,iu,xu⟩ := old_label i x ix
      obtain_dep ⟨v,jv,yv⟩ := old_label j y jy
      exact nm_inc_reflect_l Z hℓ ib (af.output_mem_of_pairMember ix) (af.output_mem_of_pairMember jy)
        (bℓ v (be.1.1.output_mem_of_pairMember yv)) xu yv (ie.2 i hi j hj ij u v iu jv)⟩
  have labels : Cp0_d m n ℓ a e' e := ⟨fn0_of_function_l kp (ae.1.1.mono_target_l I (fun x hx => bℓ x (ab x hx))),
    fun i hi => by
      obtain_dep ⟨j,hj,ij⟩ := af.2.2 i hi
      obtain_dep ⟨x,ix,jx⟩ := old_label i j ij
      exact ⟨j,hj,x,bℓ x (be.1.1.output_mem_of_pairMember jx),ij,jx,ix⟩⟩
  obtain_dep ⟨u,L,j,read,push,fL,comp,lift,elem⟩ := nm_component_elementary_l Z hZFC hw hκ wκ measure
    hm hn (fn0_of_function_l kp af) ia hd he hp hq v w source ff fg old new
  refine ⟨j,elem,fun A₀ b x y aj ax by₀ => ?_⟩
  obtain_dep ⟨f,t,fp,tx,st,table⟩ := (oldChart A₀ x).mp ax
  have fF := old.map.projection.input_mem_of_pairMember fp
  obtain_dep ⟨g,hg,fg⟩ := fL.2.2 f fF
  obtain_dep ⟨b',_,gb⟩ := new.map.projection.2.2 g hg
  have eq := elem.1.1.1.2 A₀ b' b (lift f g A₀ b' fg fp gb) aj
  subst b
  have ht := (terms t).mp (qr.bound_l tx).1
  have cover {h s} (ts : KPair_d M t h s) i a (ia : Rd_entry_d i a s) : M.mem a A := by
    obtain_dep ⟨c,d,td,all⟩ := st
    exact all i a ((kpair_injective_l M ts td).2 ▸ ia)
  have spec := nm_component_project_rep_l Z space funs ht ae be (fn0_of_function_l kp af)
    bℓ labels he push.1 (fun z r h => ((read z r).mp h).2) (fun _ _ ts => cover ts)
    (old.map.functions f fF) ((comp f g).mp fg).2 table
  have bx := (newChart b' x).mpr ⟨g,t,gb,tx,by
    obtain_dep ⟨h,s,ts,all⟩ := st
    exact ⟨h,s,ts,fun i a ia => ab a (all i a ia)⟩,spec⟩
  exact fv.2 _ _ _ bx by₀

/-- 任意包含首标签的有限支撑商中，恰由首标签以下的代表给出的部分
与原模型的实际正规超幂同构。 -/
theorem nm_support_one_l
    {ω κ ℓ U o n S G X L A R E q C T B F p N V d : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (empty : ∀ i, ¬ M.mem i o) (one : M.SuccessorOf n o)
    (hn : M.mem n ω) (nℓ : M.MemberSubset n ℓ) (hb : M.mem B X)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ s t, Rd_entry_d s t R ↔ M.mem s A ∧ M.mem t A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    {H : M.Domain} (diag : ∀ x y, Rd_entry_d x y H ↔ M.mem x X ∧ x = y)
    (eqv : ∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U H s t)
    (mem : ∀ x y, Rd_entry_d x y L ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (quot : Nm_quotient_d Z A R E q C T) (ff : M.IsFunctionSpace I F κ X)
    (old : Rp_model_d I κ X U L d F p N V) :
    ∃ j, M.IsSetInjectionFromTo I j N C ∧
      (∀ a b x y, Rd_entry_d a x j → Rd_entry_d b y j → (Rd_entry_d a b V ↔ Rd_entry_d x y T)) ∧
      (∀ x, (∃ a, Rd_entry_d a x j) ↔ ∃ t, Rd_entry_d t x q ∧ Nm_supported_d n t) ∧
      ∀ f a x v, Rd_entry_d f a p → M.mem v X → Rs_const_d κ v f → Rd_entry_d a x j →
        ∃ t g s, Rd_entry_d t x q ∧ Nm_term_d Z ω o G t ∧ KPair_d M t g s ∧ Rs_const_d S v g := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨e,fe,ids⟩ := fn0_identity_l kp n
  have ef := fn0_function_l kp fe
  have be : M.IsSetBijectionFromTo I e n n := ⟨⟨ef,fun i j a ia ja =>
    ((ids i a).mp ia).2.trans ((ids j a).mp ja).2.symm⟩,fun a ha => ⟨a,ha,(ids a a).mpr ⟨ha,rfl⟩⟩⟩
  have en := KP.successor_isOrdinal kp (Structure.IsOrdinal.of_no_members empty) one
  have ei : M.IsIncreasingOrdinalSequence I e n := by
    exact ⟨⟨⟨en,ef.1,ef.2.1⟩,fun i hi a ia => ((ids i a).mp ia).2 ▸ en.mem hi⟩,
      fun i _ j _ ij a b ia jb => ((ids j b).mp jb).2 ▸ ((ids i a).mp ia).2 ▸ ij⟩
  obtain_dep ⟨D,dD⟩ := ZF.exists_functionSpace Z I n κ
  have hd z := (dD z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z κ
  obtain_dep ⟨Q,hQ⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨W,pow⟩ := nm_power_exists_l Z (n := n) (D := D) (U := U)
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn hd pow
  obtain_dep ⟨J,fJ⟩ := ZF.exists_functionSpace Z I D X
  obtain_dep ⟨g,fg,_⟩ := ZF.exists_constantFunction Z I (source := D) hb
  obtain_dep ⟨d',p',N',V',next⟩ := rp_model_exists_l I Z ultra.1.base_l
    (fun f hf => fn0_of_function_l kp ((fJ f).mp hf)) ⟨g,(fJ g).mpr fg⟩ L
  obtain_dep ⟨u,L',i,ut,table,lift,bi,_,atom⟩ := nm_component_one_l Z hw hκ wκ measure empty one hn hd hP hQ pow ff fJ old next
  obtain_dep ⟨k,ik,read,rel,range⟩ := nm_component_embedding_l Z hw hκ wκ hℓ measure space funs
    hn be ei nℓ hd pow hb fJ next terms edge diag eqv mem quot
  obtain_dep ⟨j,fj,cj⟩ := ZF.exists_compositionFunction Z I bi.1.1 ik.1
  refine ⟨j,⟨fj,?_⟩,?_,?_,?_⟩
  · intro a b x ax bx
    obtain_dep ⟨_,a',aa,ax'⟩ := (cj a x).mp ax
    obtain_dep ⟨_,b',bb,bx'⟩ := (cj b x).mp bx
    exact bi.1.2 a b a' aa ((ik.2 a' b' x ax' bx').symm ▸ bb)
  · intro a b x y ax by₀
    obtain_dep ⟨_,a',aa,ax'⟩ := (cj a x).mp ax
    obtain_dep ⟨_,b',bb,bt⟩ := (cj b y).mp by₀
    exact (atom a b a' b' aa bb).trans (rel a' b' x y ax' bt)
  · intro x
    refine Iff.trans ?_ (range x)
    constructor
    · rintro ⟨a,ax⟩
      obtain_dep ⟨_,a',_,ax'⟩ := (cj a x).mp ax
      exact ⟨a',ax'⟩
    · rintro ⟨a',ax'⟩
      obtain_dep ⟨a,ha,aa⟩ := bi.2 a' (ik.1.input_mem_of_pairMember ax')
      exact ⟨a,(cj a x).mpr ⟨ha,a',aa,ax'⟩⟩
  · intro f a x v fa hv constant ax
    obtain_dep ⟨g,gg,vg⟩ := ZF.exists_constantFunction Z I (source := S) hv
    obtain_dep ⟨s,fs,_⟩ := ZF.exists_constantFunction Z I (source := o) (nℓ o one.predecessor_mem)
    obtain_dep ⟨t,tgs⟩ := (I).total g s
    have oω := (hw.isOrdinal kp).transitive n hn o one.predecessor_mem
    have si : M.IsIncreasingOrdinalSequence I s o := ⟨⟨⟨Structure.IsOrdinal.of_no_members empty,fs.1,fs.2.1⟩,
      fun i hi => (empty i hi).elim⟩,fun i hi => (empty i hi).elim⟩
    have tf : Nm_term_d Z ω ℓ G t := ⟨g,s,o,tgs,(funs g).mpr gg,oω,fn0_of_function_l kp fs,si⟩
    have t₀ : Nm_term_d Z ω o G t := ⟨g,s,o,tgs,(funs g).mpr gg,oω,
      (fn0_of_function_l kp fs).retarget_l (fun i _ ia => (empty i (fs.input_mem_of_pairMember ia)).elim),si⟩
    have st : Nm_supported_d n t := ⟨g,s,tgs,fun i _ ia => (empty i (fs.input_mem_of_pairMember ia)).elim⟩
    obtain_dep ⟨r,fr,spec⟩ := nm_component_rep_l Z space funs tf be hd (fun h z tz i a ia =>
      (empty i (fs.input_mem_of_pairMember ((kpair_injective_l M tgs tz).2.symm ▸ ia))).elim)
    have value z y (zy : Rd_entry_d z y r) : y = v := by
      obtain_dep ⟨_,_,_,_,h,s,b,ts,by₀,_⟩ := (spec z y).mp zy
      exact ((vg b y).mp ((kpair_injective_l M ts tgs).1 ▸ by₀)).2
    have fD := old.map.projection.input_mem_of_pairMember fa
    have comp : Cp0_d D κ X u f r := ⟨fn0_of_function_l kp fr,fun z hz => by
      obtain_dep ⟨b,hb,ob⟩ := ((hd z).mp hz).2.1 o one.predecessor_mem
      obtain_dep ⟨y,_,zy⟩ := fr.2.2 z hz
      exact ⟨b,hb,v,hv,(ut z b).mpr ⟨hz,ob⟩,constant b hb,value z y zy ▸ zy⟩⟩
    have rr := (fJ r).mpr fr
    obtain_dep ⟨a',_,ra⟩ := next.map.projection.2.2 r rr
    obtain_dep ⟨y,_,ty⟩ := quot.projection.function.2.1 t ((terms t).mpr tf)
    have ay := (cj a y).mpr ⟨old.map.projection.output_mem_of_pairMember fa,a',
      lift f r a a' ((table f r).mpr ⟨fD,comp⟩) fa ra,(read a' y).mpr ⟨r,t,ra,ty,st,spec⟩⟩
    exact_pack ⟨t,g,s,fj.1.2 a y x ay ax ▸ ty,t₀,tgs,fun b hb => (vg b v).mpr ⟨hb,rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
