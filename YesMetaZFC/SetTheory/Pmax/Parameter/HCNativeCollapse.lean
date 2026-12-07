import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePrefix
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject
import YesMetaZFC.Model.Forcing.Proper.Elementary.Membership
import YesMetaZFC.SetTheory.Ord.Code.Admissible

/-! # 背景合法实数码在实际准备模型内的传递坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

private set_predicate Kc_relation_pair_d / kc_relation_pair_m (ω f g b e) in M :=
  ⟪∃ i ∈ ω, ∃ j ∈ ω, kpair0_sat_l(e,i,j) ∧ Kc_edge_d(f,g,b,i,j)⟫

/-- 模型在原 ω 和 ω×ω 上有界分离，得到与母背景逐个端点相同的关系。 -/
private theorem kc_relation_native_l {X c R ω L f g b : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (wX : M.mem ω X) (lX : M.mem L X) (fX : M.mem f X) (gX : M.mem g X) (bX : M.mem b X)
    (prod : M.IsCartesianProduct I L ω ω) (ff : Fn0_d ω ω f) (fg : Fn0_d ω ω g) :
    ∃ D S, M.mem D X ∧ M.mem S X ∧ M.MemberSubset D ω ∧ Kc_rel_d f g b D S := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 3 := ⟨fun i => [⟨f,fX⟩,⟨g,gX⟩,⟨b,bX⟩].get i,fun _ => ⟨b,bX⟩⟩
  let φ : UnarySchema 3 := {
    code := closedₛ[kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl] kc_bit_m (.bound 1) (.bound 2) (.bound 3) .newest .newest }
  obtain_dep ⟨D,dX,hD⟩ := kq_separate_delta_l Z src tr sep φ (by
    simp only [schema_read, φ]
    exact kc_bit_delta_l ..) ρ ⟨ω,wX⟩
  let σ : Env N 4 := ρ.push ⟨ω,wX⟩
  let ψ : UnarySchema 4 := {
    code := closedₛ[kc_relation_pair_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] kc_relation_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  obtain_dep ⟨S,sX,hS⟩ := kq_separate_delta_l Z src tr sep ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kc_edge_delta_l ..)))) σ ⟨L,lX⟩
  let η : Env M 3 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  let ξ : Env M 4 := image_env_l (Subtype.val : N.Domain → M.Domain) σ
  have hd i : φ.denote η i ↔ Kc_bit_d f g b i i :=
    readₛ kc_bit_sat_l Z.1 (η.push i) (.bound 1) (.bound 2) (.bound 3) .newest .newest
  have hs e : ψ.denote ξ e ↔ Kc_relation_pair_d ω f g b e :=
    readₛ kc_relation_pair_sat_l Z.1 (ξ.push e) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have ends {i j} (h : Kc_bit_d f g b i j) : M.mem i ω ∧ M.mem j ω := by
    obtain_dep ⟨k,ki,kj,_⟩ := kc_bit_rows_l.mp h
    exact ⟨(ff.bound_l ki).2,(fg.bound_l kj).2⟩
  refine_pack ⟨D,S,dX,sX,fun i hi => ((hD i).mp hi).1,
    ⟨fun i => (hD i).trans ((and_congr_right fun _ => hd i).trans ⟨And.right,fun h => ⟨(ends h).1,h⟩⟩),?_⟩⟩
  intro i j
  constructor
  · rintro ⟨e,eij,he⟩
    obtain_dep ⟨a,_,c,_,eac,ac⟩ := (hs e).mp ((hS e).mp he).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M eij eac
    exact ac
  · intro h
    obtain_dep ⟨e,code⟩ := (I).total i j
    have iw := (ends h.1).1
    have jw := (ends h.2.1).1
    exact ⟨e,code,(hS e).mpr ⟨(prod e).mpr ⟨i,iw,j,jw,code⟩,
      (hs e).mpr ⟨i,iw,j,jw,code,h⟩⟩⟩

/-- 给定实际关系的良基、外延和根证书，在弱模型内构造整张坍塌图。 -/
private theorem kc_collapse_decoded_native_l {X c R ω o f g b D S : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (ow : M.mem o ω) (wX : M.mem ω X) (fX : M.mem f X) (gX : M.mem g X) (bX : M.mem b X)
    (dX : M.mem D X) (sX : M.mem S X) (sub : M.MemberSubset D ω)
    (decode : Kc_rel_d f g b D S) (good : Kc_valid_d o D S) :
    ∃ T F x, M.mem T X ∧ M.mem F X ∧ M.mem x X ∧ Kc_iso_d ω o f g b D T F x := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let d : N.Domain := ⟨D,dX⟩
  let s : N.Domain := ⟨S,sX⟩
  let z : N.Domain := ⟨o,tr ω wX o ow⟩
  have mem (a b : N.Domain) : N.mem a b ↔ M.mem a.val b.val := smem_member_l I src.1 src.2 a b
  have edge (a b : N.Domain) : Rd_entry_d a b s ↔ Rd_entry_d a.val b.val S :=
    smem_entry_l I src.1 src.2 tr a b s
  have wf : Wf_rel_d d s := by
    intro B hB ne
    have subset : M.MemberSubset B.val D := fun a ha =>
      (mem ⟨a,tr B.val B.property a ha⟩ d).mp (hB ⟨a,tr B.val B.property a ha⟩ ((mem _ B).mpr ha))
    obtain_dep ⟨u,hu⟩ := ne
    obtain_dep ⟨a,ha,minimal⟩ := good.wf B.val subset ⟨u.val,(mem u B).mp hu⟩
    exact ⟨⟨a,tr B.val B.property a ha⟩,(mem _ B).mpr ha,fun b hb e =>
      minimal b.val ((mem b B).mp hb) ((edge b _).mp e)⟩
  have ext : Wc_ext_d d s := by
    intro a ad b bd agree
    apply Subtype.ext
    apply good.ext a.val ((mem a d).mp ad) b.val ((mem b d).mp bd)
    intro k kd
    let q : N.Domain := ⟨k,tr D dX k kd⟩
    exact (edge q a).symm.trans ((agree q ((mem q d).mpr kd)).trans (edge q b))
  obtain_dep ⟨T,F,trans,_,bij,edges⟩ := wc_iso_l kpX sep wf ext
  obtain_dep ⟨x,_,zx⟩ := bij.1.1.2.2 z ((mem z d).mpr good.root)
  let w : N.Domain := ⟨ω,wX⟩
  let f₀ : N.Domain := ⟨f,fX⟩
  let g₀ : N.Domain := ⟨g,gX⟩
  let b₀ : N.Domain := ⟨b,bX⟩
  have bit (i : N.Domain) : Kc_bit_d f₀ g₀ b₀ i i ↔ Kc_bit_d f g b i.val i.val := by
    let ρ : Env N 4 := ⟨fun k => [f₀,g₀,b₀,i].get k,fun _ => i⟩
    let η : Env M 4 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
    exact (kc_bit_sat_l kpX.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 3)).symm.trans
      ((smem_delta_image_l I src tr (kc_bit_delta_l ..) ρ).trans
        (kc_bit_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 3)))
  have e (i j : N.Domain) : Kc_edge_d f₀ g₀ b₀ i j ↔ Rd_entry_d i j s := by
    let ρ : Env N 5 := ⟨fun k => [f₀,g₀,b₀,i,j].get k,fun _ => i⟩
    let η : Env M 5 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
    exact (kc_edge_sat_l kpX.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((smem_delta_image_l I src tr (kc_edge_delta_l ..) ρ).trans
        ((kc_edge_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).trans
          ((decode.edges _ _).symm.trans (edge i j).symm)))
  have cert : Kc_iso_d w z f₀ g₀ b₀ d T F x :=
    ⟨fun i hi => (mem i w).mpr (sub i.val ((mem i d).mp hi)),
      fun i _ => (mem i d).trans ((decode.carrier i.val).trans (bit i).symm),
      (mem z d).mpr good.root,trans,fn0_of_function_l kpX bij.1.1,bij.2,
      fun i _ j _ y _ => bij.1.2 i j y,zx,fun i _ j _ a _ b _ ia jb => (e i j).trans (edges i j a b ia jb)⟩
  let ρ : Env N 9 := ⟨fun i => [w,z,f₀,g₀,b₀,d,T,F,x].get i,fun _ => x⟩
  let η : Env M 9 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have h := (kc_iso_sat_l kpX.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mpr cert
  have actual : Kc_iso_d ω o f g b D T.val F.val x.val :=
    (kc_iso_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mp ((smem_delta_image_l I src tr (kc_iso_delta_l ..) ρ).mp h)
  exact_pack ⟨T.val,F.val,x.val,T.property,F.property,x.property,actual⟩

/-- 合法码的良基性和外延性下传到真实关系，实际 KP 与分离产生全坍塌图。 -/
theorem kc_collapse_native_l {X c R ω L o A B f g b : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (hz : ∀ x, ¬ M.mem x o) (ow : M.mem o ω)
    (wX : M.mem ω X) (lX : M.mem L X) (fX : M.mem f X) (gX : M.mem g X) (bX : M.mem b X)
    (prod : M.IsCartesianProduct I L ω ω) (ff : Fn0_d ω ω f) (fg : Fn0_d ω ω g)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r)
    (valid : Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ D T F x, M.mem D X ∧ M.mem T X ∧ M.mem F X ∧ M.mem x X ∧ Kc_iso_d ω o f g b D T F x := by
  obtain_dep ⟨D,S,dX,sX,sub,decode⟩ := kc_relation_native_l Z src tr sep wX lX fX gX bX prod ff fg
  have good := (kc_valid_truth_l Z hw dc hz ow Breal ff sub decode).mp valid
  obtain_dep ⟨T,F,x,tX,FX,xX,iso⟩ := kc_collapse_decoded_native_l Z src tr kpX sep ow wX fX gX bX dX sX sub decode good
  exact_pack ⟨D,T,F,x,dX,tX,FX,xX,iso⟩

/-- 同一实数的两份实际坍塌逐值一致，特别是根值一致。 -/
theorem Kc_iso_d.root_eq_l (ext : Extensional M) (wf : WellFounded M.mem)
    {ω z f g b D T F x D' T' G y : M.Domain}
    (h : Kc_iso_d ω z f g b D T F x) (k : Kc_iso_d ω z f g b D' T' G y) : x = y := by
  have same i : M.mem i D ↔ M.mem i D' :=
    ⟨fun hi => (k.2.1 i (h.1 i hi)).mpr ((h.2.1 i (h.1 i hi)).mp hi),
      fun hi => (h.2.1 i (k.1 i hi)).mpr ((k.2.1 i (k.1 i hi)).mp hi)⟩
  have agree a : ∀ i c, Rd_entry_d i a F → Rd_entry_d i c G → a = c := by
    induction a using wf.induction with
    | h a ih =>
      intro i c ia ic
      apply ext.eq_of_same_members a c
      intro u
      constructor
      · intro ua
        obtain_dep ⟨j,_,ju,e⟩ := h.child_l ia ua
        obtain_dep ⟨v,_,jv⟩ := k.fn_l.2.1 j ((same j).mp (h.fn_l.bound_l ju).1)
        exact (ih u ua j v ju jv).symm ▸ (k.edge_l jv ic).mp e
      · intro uc
        obtain_dep ⟨j,_,ju,e⟩ := k.child_l ic uc
        obtain_dep ⟨v,_,jv⟩ := h.fn_l.2.1 j ((same j).mpr (k.fn_l.bound_l ju).1)
        have va := (h.edge_l jv ia).mp e
        exact (ih v va j u jv ju) ▸ va
  exact agree x z y h.root_l k.root_l

/-- 已有背景坍塌的实数，只需弱模型内部读码、KP 和全分离即可恢复原根。
    背景已有的同构直接见证良基性，此处无需依赖选择或实数空间的真值判据。 -/
theorem Kc_iso_d.decode_owned_l {X c R ω L z f g b D T F x : M.Domain}
    (cert : Kc_iso_d ω z f g b D T F x) (wf : WellFounded M.mem)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (zw : M.mem z ω) (wX : M.mem ω X) (lX : M.mem L X) (fX : M.mem f X) (gX : M.mem g X)
    (bX : M.mem b X) (prod : M.IsCartesianProduct I L ω ω) (ff : Fn0_d ω ω f) (fg : Fn0_d ω ω g) :
    ∃ U G, M.mem D X ∧ M.mem U X ∧ M.mem G X ∧ M.mem x X ∧ Kc_iso_d ω z f g b D U G x := by
  obtain_dep ⟨B,S,bD,sX,sub,decode⟩ := kc_relation_native_l Z src tr sep wX lX fX gX bX prod ff fg
  have eq : B = D := Z.1.eq_of_same_members B D fun i =>
    ⟨fun hi => (cert.2.1 i (sub i hi)).mpr ((decode.carrier i).mp hi),
      fun hi => (decode.carrier i).mpr ((cert.2.1 i (cert.1 i hi)).mp hi)⟩
  subst B
  obtain_dep ⟨V,well,mems⟩ := wf_membership_l Z T
  have edge {i j a v} (ia : Rd_entry_d i a F) (jv : Rd_entry_d j v F) : Rd_entry_d i j S ↔ M.mem a v :=
    (decode.edges i j).trans (cert.edge_l ia jv)
  have good : Kc_valid_d z D S := by
    refine ⟨cert.2.2.1,?_,wf_of_map_l Z well cert.fn_l (fun i j a v ij ia jv =>
      (mems a v).mpr ⟨(cert.fn_l.bound_l ia).2,(cert.fn_l.bound_l jv).2,(edge ia jv).mp ij⟩)⟩
    intro i iD j jD agree
    obtain_dep ⟨a,_,ia⟩ := cert.fn_l.2.1 i iD
    obtain_dep ⟨v,_,jv⟩ := cert.fn_l.2.1 j jD
    have av : a = v := Z.1.eq_of_same_members a v fun u => by
      constructor
      · intro ua
        obtain_dep ⟨k,_,ku,ki⟩ := cert.child_l ia ua
        exact (edge ku jv).mp ((agree k (cert.fn_l.bound_l ku).1).mp ((decode.edges k i).mpr ki))
      · intro uv
        obtain_dep ⟨k,_,ku,kj⟩ := cert.child_l jv uv
        exact (edge ku ia).mp ((agree k (cert.fn_l.bound_l ku).1).mpr ((decode.edges k j).mpr kj))
    exact cert.inj_l ia (av.symm ▸ jv)
  obtain_dep ⟨U,G,y,uX,gX',yX,iso⟩ := kc_collapse_decoded_native_l Z src tr kpX sep zw wX fX gX bX bD sX sub decode good
  have xy := cert.root_eq_l Z.1 wf iso
  exact_pack ⟨U,G,bD,uX,gX',xy.symm ▸ yX,xy.symm ▸ iso⟩

private noncomputable def kc_column_m {n} (right : Bool) (ω L J p : Term n) : Formula 1 n :=
  let lift (t : Term n) := t.weaken.weaken.weaken
  Formula.existsMem ω (Formula.existsMem ω.weaken (Formula.existsMem ω.weaken.weaken
    (.conj (kpair0_m (lift p) (.bound 2) (.bound 1))
      (if right then kq_pair_m (lift L) (lift J) .newest (.bound 1) (.bound 2)
       else kq_pair_m (lift L) (lift J) (.bound 1) .newest (.bound 2)))))

/-- 两个逆配对坐标由工作模型自己的自然数表有界分离，原回嵌仅用于原表的取得。 -/
theorem kc_index_native_l {X c R ω L J : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (hw : M.IsOmega ω) (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (prod : M.IsCartesianProduct I L ω ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k) :
    ∃ f g, M.mem f X ∧ M.mem g X ∧ Kc_index_d I ω f g := by
  obtain_dep ⟨f,g,index⟩ := kc_index_exists_l Z hw
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 3 := ⟨fun i => [⟨ω,wX⟩,⟨L,lX⟩,⟨J,jX⟩].get i,fun _ => ⟨L,lX⟩⟩
  let η : Env M 3 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have column (right : Bool) {F : M.Domain} (fn : Fn0_d ω ω F)
      (edges : ∀ k a, Rd_entry_d k a F ↔
        ∃ b, M.mem b ω ∧ (if right then Kq_pair_d L J b a k else Kq_pair_d L J a b k)) :
      M.mem F X := by
    let φ : UnarySchema 3 := {
      code := closedₛ[by
        cases right <;> simp -implicitDefEqProofs [kc_column_m,Definitional.Formula.FreeClosed,kq_pair_m]] kc_column_m right (.bound 1) (.bound 2) (.bound 3) .newest }
    have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
      cases right <;> simp only [schema_read, φ, kc_column_m, Bool.false_eq_true, ite_false, ite_true] <;>
        exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kq_pair_delta_l ..))))
    obtain_dep ⟨D,dX,spec⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨L,lX⟩
    have read p : φ.denote η p ↔ ∃ k, M.mem k ω ∧ ∃ a, M.mem a ω ∧ ∃ b, M.mem b ω ∧
        KPair_d M p k a ∧ (if right then Kq_pair_d L J b a k else Kq_pair_d L J a b k) := by
      cases right <;> simp only [φ,schema_eval,kc_column_m,ite_false,ite_true,Bool.false_eq_true,
        Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,kq_pair_sat_l Z.1] <;> rfl
    have eq : D = F := Z.1.eq_of_same_members _ _ fun p => by
      constructor
      · intro h
        obtain_dep ⟨k,_,a,_,b,bw,code,test⟩ := (read p).mp ((spec p).mp h).2
        obtain_dep ⟨q,hq,qF⟩ := (edges k a).mpr ⟨b,bw,test⟩
        exact ((I).unique hq code) ▸ qF
      · intro h
        obtain_dep ⟨k,kw,a,aw,code⟩ := fn.1 p h
        obtain_dep ⟨b,bw,test⟩ := (edges k a).mp ⟨p,code,h⟩
        exact (spec p).mpr ⟨(prod p).mpr ⟨k,kw,a,aw,code⟩,(read p).mpr ⟨k,kw,a,aw,b,bw,code,test⟩⟩
    exact eq ▸ dX
  refine ⟨f,g,column false index.fst ?_,column true index.snd ?_,index⟩
  · intro k a
    constructor
    · intro ka
      obtain_dep ⟨b,bw,kb⟩ := index.snd.2.1 k (index.fst.bound_l ka).1
      exact ⟨b,bw,(table a b k).mpr ((index.read k a b).mp ⟨ka,kb⟩)⟩
    · rintro ⟨b,_,h⟩
      exact ((index.read k a b).mpr ((table a b k).mp h)).1
  · intro k a
    constructor
    · intro ka
      obtain_dep ⟨b,bw,kb⟩ := index.fst.2.1 k (index.snd.bound_l ka).1
      exact ⟨b,bw,(table b a k).mpr ((index.read k b a).mp ⟨kb,ka⟩)⟩
    · rintro ⟨b,_,h⟩
      exact ((index.read k b a).mpr ((table b a k).mp h)).2

/-- 把背景的规范自然数配对表读回同一个弱传递模型。两个逆坐标图由逐项唯一性识别。 -/
theorem Kc_index_d.owned_l {X c R ω f g : M.Domain} (index : Kc_index_d I ω f g)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (hw : M.IsOmega ω) (wX : M.mem ω X) (native : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wX⟩) :
    ∃ L, M.mem L X ∧ M.IsCartesianProduct I L ω ω ∧ M.mem f X ∧ M.mem g X := by
  let W := smdl_structure_l I (R := R) src.1.2.1
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  obtain_dep ⟨L,α,J,square,bj⟩ := oc_admissible_square_l Z kpX sep e ei full (native.isOrdinal kpX)
  have sq := (oc_square_image_l e ei full kpX kp).mp square
  have prod := (oc_grid_read_l Z.1 (KP.exists_pair kp)).mp sq.2.1
  have tbl i j k : Kq_pair_d L.val J.val i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k := by
    constructor
    · rintro ⟨p,pL,tag,pk⟩
      obtain_dep ⟨a,aw,c,cw,pair⟩ := (prod p).mp pL
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact ⟨aw,cw,((sq.codes_l Z _ _ k).mpr ⟨p,pL,tag,pk⟩).1⟩
    · rintro ⟨iw,jw,code⟩
      obtain_dep ⟨p,tag⟩ := (I).total i j
      have pL := (prod p).mpr ⟨i,iw,j,jw,tag⟩
      obtain_dep ⟨d,_,pd⟩ := sq.2.2.2.1.2.1 p pL
      have dk := oc_pair_unique_l I Z ((sq.codes_l Z i j d).mpr ⟨p,pL,tag,pd⟩).1 code
      exact ⟨p,pL,tag,dk ▸ pd⟩
  obtain_dep ⟨f',g',fX,gX,new⟩ := kc_index_native_l Z src tr sep hw wX L.property J.property prod tbl
  have read {k i j} (ki : Rd_entry_d k i f) (kj : Rd_entry_d k j g) := (new.read k i j).mpr ((index.read k i j).mp ⟨ki,kj⟩)
  have ef := index.fst.ext_l Z.1 new.fst (fun k kw => by
    obtain_dep ⟨i,_,ki⟩ := index.fst.2.1 k kw
    obtain_dep ⟨j,_,kj⟩ := index.snd.2.1 k kw
    exact ⟨i,ki,(read ki kj).1⟩)
  have eg := index.snd.ext_l Z.1 new.snd (fun k kw => by
    obtain_dep ⟨i,_,ki⟩ := index.fst.2.1 k kw
    obtain_dep ⟨j,_,kj⟩ := index.snd.2.1 k kw
    exact ⟨j,kj,(read ki kj).2⟩)
  exact ⟨L.val,L.property,prod,ef.symm ▸ fX,eg.symm ▸ gX⟩

end YesMetaZFC.SetTheory.Pmax
