import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingCandidate
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementTree

section _merged_0_MeasureForcingLabels
/-! # 实际提升商中的候选标签界和下降边绝对性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem rq_label_bound_at_l {U_t C L U c X A δ q a : M.Domain} (fn : Fn0_d U_t C L)
    (uc : Rd_entry_d U c L) (code : Rd_quad_d c X A δ q) :
    Rq_label_bound_d L U a ↔ M.mem a δ := by
  refine ⟨?_,fun h => ⟨c,X,A,δ,q,uc,code,h⟩⟩
  rintro ⟨d,Y,B,γ,r,ud,code',ag⟩
  have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 U d c ud uc
  subst d
  exact (code'.unique_l code).2.2.1 ▸ ag

include ei ef in
theorem rq_label_bound_image_l {ω P κ θ U_t C L U a : M.Domain} {V_t D K π V : N.Domain}
    (old : Rq_pool_quotients_d Z ω P θ U_t C L) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t D K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t L V_t K π)
    (uv : Rd_entry_d (e U) V π) (u_t : M.mem U U_t) :
    Rq_label_bound_d L U a ↔ Rq_label_bound_d K V (e a) := by
  obtain_dep ⟨c,_,uc⟩ := old.function.2.1 U u_t
  obtain_dep ⟨n,X,A,δ,q,_,code,_,_,_⟩ := old.row U c uc
  obtain_dep ⟨d,A',r,vd,cd,_,_,_,_,_⟩ := lifted.read U c X A δ q V uc code uv
  exact (rq_label_bound_at_l Z old.function uc code).trans
    ((image_member_l e ei ef).symm.trans (rq_label_bound_at_l ZN new.function vd cd).symm)

include ei ef in
/-- 一条已加载的候选边在原商表和提升商表中有相同的下降真值。 -/
theorem rq_label_step_image_l {ω P Q T s t ℓ κ θ U_t C L n m U V a b : M.Domain}
    {V_t D K π U' V' : N.Domain}
    (old : Rq_pool_quotients_d Z ω P θ U_t C L) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t D K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t L V_t K π)
    (cand : Rq_candidate_d ω P Q T s t) (ft : Fn0_d ℓ U_t t)
    (nU : Rd_entry_d n U t) (mV : Rd_entry_d m V t) (nm : M.MemberSubset n m)
    (uu : Rd_entry_d (e U) U' π) (vv : Rd_entry_d (e V) V' π) :
    Rq_label_step_d θ L U V a b ↔ Rq_label_step_d (e θ) K U' V' (e a) (e b) := by
  let kp := ZF.modelsKP Z
  have fn := (fn0_function_l kp ft).1.2
  obtain_dep ⟨c,X,A,δ,q,uc,cc,xx,u,h⟩ := old.at_l Z (ft.bound_l nU).2 cand nU fn
  obtain_dep ⟨d,Y,B,γ,r,vd,dd,yy,v,k⟩ := old.at_l Z (ft.bound_l mV).2 cand mV fn
  obtain_dep ⟨c',A',q',uc',cc',u',_,ub,h',qr⟩ := lifted.read U c X A δ q U' uc cc uu
  obtain_dep ⟨d',B',r',vd',dd',v',_,vb,k',rr⟩ := lifted.read V d Y B γ r V' vd dd vv
  have sx := (rq_words_l Z).mp xx
  have sy := (rq_words_l Z).mp yy
  obtain_dep ⟨t₀,fp,law⟩ := rq_prefix_map_l Z nm sx sy
  have push := (rq_project_iff_push_l Z sx sy u.1 law).mp (cand.2 n m U V nU mV nm)
  have push' := rq_push_image_l Z ZN e ei ef fp push v' u' vb ub
  have lift z := rq_lift_value_image_l Z ZN e ei ef fp push h k h' k'
    v.1 u.1 v'.1 u'.1 push' qr rr a z
  have law' := rq_prefix_law_image_l Z ZN e ei ef fp law
  have fp' := (rq_fn_image_l Z ZN e ei ef Y X t₀).mp fp
  refine (rq_label_step_at_l Z old.function uc vd cc dd fp law).trans
    (?_ : (∃ z, Rq_lift_value_d Y X θ t₀ q r a z ∧ M.mem b z) ↔ _)
  refine Iff.trans ?_ (rq_label_step_at_l ZN new.function uc' vd' cc' dd' fp' law').symm
  constructor
  · rintro ⟨z,az,bz⟩
    exact ⟨e z,(lift z).mp az,(image_member_l e ei ef).mpr bz⟩
  · rintro ⟨z,az,bz⟩
    have zg : N.mem z (e γ) := az.elim fun f ⟨g,_,gz,_⟩ => k'.function.output_mem_of_pairMember gz
    obtain ⟨z₀,_,rfl⟩ := (ef γ z).mp zg
    exact ⟨z₀,(lift z₀).mpr az,(image_member_l e ei ef).mp bz⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureForcingLabels

section _merged_1_MeasureForcingNodes
/-! # 地面互补树在实际提升解释下逐节点不变 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
/-- 编号、候选边和标签三者在同一有限阶段逐项对应。 -/
theorem rq_checks_image_l {ω P Q T U_t L i κ θ C D k s f Λ : M.Domain}
    {V_t i' C' K π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (kw : M.mem k ω)
    (words : Fseq_space_d I ω U_t L) (ii : M.IsSetFunctionFromTo I i L ω)
    (old : Rq_pool_quotients_d Z ω P θ U_t C D) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t C' K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t D V_t K π)
    (index : ∀ t' j, Rd_entry_d t' j i' ↔ ∃ t k, Rd_entry_d t k i ∧ e k = j ∧ Fseq_recode_d J π (e t) t')
    (ff : Fn0_d k Λ f) :
    Rq_checks_d ω P Q T U_t i θ D k s f ↔
      Rq_checks_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e k) (e s) (e f) := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have ow := hw.isOrdinal kp
  have mem {a b} := image_member_l e ei ef (a := a) (b := b)
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZN.1
  have suc {a b : M.Domain} := image_successor_iff_l kp ZN.1 e ei ef (a := a) (b := b)
  have pf := (fn0_function_l kp ff).1.1
  have up {t n U j} (r : Rq_ready_d ω P Q T U_t i k s t n U j) :
      ∃ t' V, Fseq_recode_d J π (e t) t' ∧ Rd_entry_d (e U) V π ∧
        Rq_ready_d (e ω) (e P) (e Q) (e T) V_t i' (e k) (e s) t' (e n) V (e j) := by
    obtain_dep ⟨jk,tj,m,mk,b,ft,nU,cand⟩ := r
    have mw := ow.transitive k kw m mk
    have tf := fn0_function_l kn ((rq_fn_image_l Z ZN e ei ef m U_t t).mp ft)
    obtain_dep ⟨t',tf',rec⟩ := ZF.fseq_compose_l J ZN lifted.map.1.1 tf
    obtain_dep ⟨V,_,uv⟩ := lifted.map.1.1.2.2 (e U) (mem.mpr (ft.bound_l nU).2)
    exact_pack ⟨t',V,rec,uv,mem.mpr jk,(index t' (e j)).mpr ⟨t,j,tj,rfl,rec⟩,e m,mem.mpr mk,suc.mp b,
      fn0_of_function_l kn tf',(rec.2 (e n) V).mpr ⟨e U,(edge n U t).mp nU,uv⟩,
      (rq_candidate_image_l Z ZN e ei ef hw hw' mw ft old lifted rec).mp cand⟩
  have down {t' n' V j'} (r : Rq_ready_d (e ω) (e P) (e Q) (e T) V_t i' (e k) (e s) t' n' V j') :
      ∃ t n U j, e n = n' ∧ e j = j' ∧ Fseq_recode_d J π (e t) t' ∧ Rd_entry_d (e U) V π ∧
        Rq_ready_d ω P Q T U_t i k s t n U j := by
    obtain_dep ⟨jk,tj',m',mk',b,ft',nV,cand⟩ := r
    obtain_dep ⟨t,j,tj,rfl,rec⟩ := (index t' j').mp tj'
    obtain_dep ⟨m,mw,tf⟩ := (words t).mp (ii.input_mem_of_pairMember tj)
    have ft := fn0_of_function_l kp tf
    have et := fn0_function_l kn ((rq_fn_image_l Z ZN e ei ef m U_t t).mp ft)
    have g := rec.function_l J ZN lifted.map.1.1 et
    have eq := (fn0_function_l kn ft').2.1.eq ZN.1 g.2.1
    subst m'
    obtain_dep ⟨u,nu,uv⟩ := (rec.2 n' V).mp nV
    obtain_dep ⟨n,U,nU,rfl,rfl⟩ := (image_entries_l e ef tf.1.1 n' u).mp nu
    exact_pack ⟨t,n,U,j,rfl,rfl,rec,uv,mem.mp jk,tj,m,mem.mp mk',suc.mpr b,ft,nU,
      (rq_candidate_image_l Z ZN e ei ef hw hw' mw ft old lifted rec).mpr cand⟩
  have bound {t n U j a} {V : N.Domain} (r : Rq_ready_d ω P Q T U_t i k s t n U j)
      (uv : Rd_entry_d (e U) V π) :
      Rq_label_bound_d D U a ↔ Rq_label_bound_d K V (e a) := by
    obtain_dep ⟨_,_,m,_,_,ft,nU,_⟩ := r
    exact rq_label_bound_image_l Z ZN e ei ef old new lifted uv (ft.bound_l nU).2
  have step {t t₁ n m U V i₀ j a b} {t' t₁' U' V' : N.Domain}
      (r : Rq_ready_d ω P Q T U_t i k s t n U i₀) (r₁ : Rq_ready_d ω P Q T U_t i k s t₁ m V j)
      (tr : Fseq_recode_d J π (e t) t') (tr₁ : Fseq_recode_d J π (e t₁) t₁')
      (uv : Rd_entry_d (e U) U' π) (vv : Rd_entry_d (e V) V' π) (b₀ : M.SuccessorOf m n) :
      (M.MemberSubset t t₁ ↔ N.MemberSubset t' t₁') ∧
        (M.MemberSubset t t₁ → (Rq_label_step_d θ D U V a b ↔ Rq_label_step_d (e θ) K U' V' (e a) (e b))) := by
    obtain_dep ⟨_,_,l,_,_,ft,nU,_⟩ := r
    obtain_dep ⟨_,_,l₁,l₁k,s₁,ft₁,mV,cand⟩ := r₁
    have tf := fn0_function_l kn ((rq_fn_image_l Z ZN e ei ef l U_t t).mp ft)
    refine ⟨(image_subset_iff_l e ei ef).symm.trans (tr.subset_l J lifted.map.1 tf tr₁),fun sub => ?_⟩
    have nn : M.MemberSubset n m := fun j hj => (b₀ j).mpr (.inl hj)
    have nu : Rd_entry_d n U t₁ := nU.elim fun p h => ⟨p,h.1,sub p h.2⟩
    exact rq_label_step_image_l Z ZN e ei ef old new lifted cand ft₁ nu mV nn uv vv
  constructor
  · intro h
    refine ⟨fun t n V j r a ja => ?_,fun t t₁ n m U V i j r r₁ b tt a a' ia ja => ?_⟩
    · obtain_dep ⟨t₀,n₀,U,i,rfl,rfl,_,uv,r₀⟩ := down r
      obtain_dep ⟨i₀,a₀,ia,eq,rfl⟩ := (image_entries_l e ef pf (e i) a).mp ja
      have eq₀ := ei eq
      subst i₀
      exact (bound r₀ uv).mp (h.1 t₀ n₀ U i r₀ a₀ ia)
    · obtain_dep ⟨t₀,n₀,U₀,i₀,rfl,rfl,tr,uv,r₀⟩ := down r
      obtain_dep ⟨u₀,m₀,V₀,j₀,rfl,rfl,ur,vv,s₀⟩ := down r₁
      obtain_dep ⟨i₁,a₀,ia₀,eq,rfl⟩ := (image_entries_l e ef pf (e i₀) a).mp ia
      obtain_dep ⟨j₁,b₀,jb₀,eq',rfl⟩ := (image_entries_l e ef pf (e j₀) a').mp ja
      have ei₀ := ei eq
      have ej₀ := ei eq'
      subst i₁ j₁
      have b₀' := suc.mpr b
      have move := step (a := a₀) (b := b₀) r₀ s₀ tr ur uv vv b₀'
      have sub := move.1.mpr tt
      exact (move.2 sub).mp (h.2 t₀ u₀ n₀ m₀ U₀ V₀ i₀ j₀ r₀ s₀ b₀' sub a₀ b₀ ia₀ jb₀)
  · intro h
    refine ⟨fun t n U i r a ia => ?_,fun t t₁ n m U V i j r r₁ b tt a a' ia ja => ?_⟩
    · obtain_dep ⟨t',V,_,uv,r'⟩ := up r
      exact (bound r uv).mpr (h.1 t' (e n) V (e i) r' (e a) ((edge i a f).mp ia))
    · obtain_dep ⟨t',U',tr,uv,r'⟩ := up r
      obtain_dep ⟨t₁',V',tr₁,vv,r₁'⟩ := up r₁
      have move := step (a := a) (b := a') r r₁ tr tr₁ uv vv b
      exact (move.2 tt).mpr (h.2 t' t₁' (e n) (e m) U' V' (e i) (e j) r' r₁' (suc.mp b)
        (move.1.mp tt) (e a) (e a') ((edge i a f).mp ia) ((edge j a' f).mp ja))

include ei ef in
/-- 每个旧配对词的互补树节点检验在实际提升中等价。 -/
theorem rq_complement_node_image_l {ω P Q T U_t L i κ θ C D Λ p : M.Domain}
    {V_t i' C' K π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (words : Fseq_space_d I ω U_t L) (ii : M.IsSetFunctionFromTo I i L ω)
    (old : Rq_pool_quotients_d Z ω P θ U_t C D) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t C' K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t D V_t K π)
    (index : ∀ t' j, Rd_entry_d t' j i' ↔ ∃ t k, Rd_entry_d t k i ∧ e k = j ∧ Fseq_recode_d J π (e t) t')
    (pf : M.IsSetRelation I p) :
    Rq_complement_node_d ω P Q T U_t i θ D Λ p ↔
      Rq_complement_node_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e Λ) (e p) := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  constructor
  · rintro ⟨k,kw,s,f,fs,ff,zip,check⟩
    exact_pack ⟨e k,(image_member_l e ei ef).mpr kw,e s,e f,(rq_fn_image_l Z ZN e ei ef k ω s).mp fs,
      (rq_fn_image_l Z ZN e ei ef k Λ f).mp ff,
      (rq_zip_image_l Z ZN e ei ef (fn0_function_l kp fs).1.1 (fn0_function_l kp ff).1.1 pf).mp zip,
      (rq_checks_image_l Z ZN e ei ef hw hw' kw words ii old new lifted index ff).mp check⟩
  · rintro ⟨k,kw,s,f,fs,ff,zip,check⟩
    obtain_dep ⟨n,s₀,nw,sf,rfl,rfl⟩ :=
      image_finite_function_pull_l Z ZN e ei ef hw hw' kw (fn0_function_l kn fs)
    obtain_dep ⟨m,f₀,_,fg,mn,rfl⟩ :=
      image_finite_function_pull_l Z ZN e ei ef hw hw' kw (fn0_function_l kn ff)
    have eq := ei mn
    subst m
    have f₀f := fn0_of_function_l kp fg
    exact_pack ⟨n,nw,s₀,f₀,fn0_of_function_l kp sf,f₀f,
      (rq_zip_image_l Z ZN e ei ef sf.1.1 fg.1.1 pf).mpr zip,
      (rq_checks_image_l Z ZN e ei ef hw hw' nw words ii old new lifted index f₀f).mpr check⟩

include ei ef in
/-- 同一棵地面树在扩张中仍由提升的局部检验定义，并识别全部新旧分支。 -/
theorem rq_complement_image_l {ω P Q T U_t L i κ θ C D Λ Y H R : M.Domain}
    {V_t i' C' K π : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (words : Fseq_space_d I ω U_t L) (ii : M.IsSetFunctionFromTo I i L ω)
    (old : Rq_pool_quotients_d Z ω P θ U_t C D) (new : Rq_pool_quotients_d ZN (e ω) (e P) (e θ) V_t C' K)
    (lifted : Rq_pool_alignment_d ZN e κ θ U_t D V_t K π)
    (index : ∀ t' j, Rd_entry_d t' j i' ↔ ∃ t k, Rd_entry_d t k i ∧ e k = j ∧ Fseq_recode_d J π (e t) t')
    (pair : M.IsCartesianProduct I Y ω Λ) (space : Fseq_space_d I ω Y H)
    (nodes : ∀ p, M.mem p R ↔ M.mem p H ∧ Rq_complement_node_d ω P Q T U_t i θ D Λ p) :
    Tree_d (e H) (e R) ∧
      (∀ p, N.mem p (e R) ↔ N.mem p (e H) ∧
        Rq_complement_node_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e Λ) p) ∧
      ∀ x, Fn0_d (e ω) (e ω) x →
        (Tp_projection_d J (e ω) (e ω) (e Y) (e H) (e R) x ↔ ∃ f, Fn0_d (e ω) (e Λ) f ∧
          Rq_checks_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e ω) x f) := by
  have val p : N.mem p (e R) ↔ N.mem p (e H) ∧
      Rq_complement_node_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e Λ) p := by
    have node {b} (bh : M.mem b H) :
        Rq_complement_node_d ω P Q T U_t i θ D Λ b ↔
          Rq_complement_node_d (e ω) (e P) (e Q) (e T) V_t i' (e θ) K (e Λ) (e b) := by
      obtain_dep ⟨n,nw,fn⟩ := (space b).mp bh
      exact rq_complement_node_image_l Z ZN e ei ef hw hw' words ii old new lifted index fn.1.1
    constructor
    · intro pr
      obtain ⟨p₀,pR,rfl⟩ := (ef R p).mp pr
      obtain_dep ⟨ph,check⟩ := (nodes p₀).mp pR
      exact ⟨(image_member_l e ei ef).mpr ph,(node ph).mp check⟩
    · rintro ⟨ph,check⟩
      obtain ⟨p₀,ph₀,rfl⟩ := (ef H p).mp ph
      exact (image_member_l e ei ef).mpr ((nodes p₀).mpr ⟨ph₀,(node ph₀).mpr check⟩)
  have pair' := image_product_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e ei ef pair
  have space' := image_fseq_l Z ZN e ei ef hw hw' space
  obtain_dep ⟨R',tree,node',proj⟩ := rq_complement_tree_l ZN hw' pair' space'
    (P := e P) (Q := e Q) (T := e T) (U_t := V_t) (e := i') (θ := e θ) («J» := K)
  have eq := ZN.1.eq_of_same_members R' (e R) fun p => (node' p).trans (val p).symm
  exact ⟨eq ▸ tree,val,eq ▸ proj⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureForcingNodes
