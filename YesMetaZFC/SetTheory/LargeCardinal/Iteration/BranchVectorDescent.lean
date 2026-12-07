import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BadBranchVector
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalCofinality
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorCardinal
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

section _merged_0_BranchVectorBound
/-! # 一个根序数的像同时界住复制树中的全部坏枝函数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_vec_bound_d / it_vec_bound_m (o G H i a) in M using Z.1 :=
  ⟪∃ g t u D f, it_map_sat_l(G,o,i,g) ∧ rd_entry0_sat_l(a,t,g) ∧
    rd_entry0_sat_l(i,u,H) ∧ kpair0_sat_l(u,D,f) ∧
    (∀ b x, rd_entry0_sat_l(b,x,f) → x ∈ t)⟫

/-- 先在每个实际结点用其函数图的秩给一个值域界，再沿根边的序数共尾性
    回到原正规高度。只有 ω 个根序数需要取共同上界。 -/
theorem It_desc_vectors_d.bound_l (CM : M.Models ZFC)
    {ω T Q G B θ H C o z W R η : M.Domain}
    (vectors : It_desc_vectors_d Z ω T Q G B θ H C)
    (diagram : It_diagram_d I ω ω T Q G) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x o) (oz : Rd_entry_d o z Q) (mW : Smem_d I z W R)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W)
    (cofinal : ∀ i j g, It_map_d G i j g → It_ord_cofinal_d Q i j g)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X S, Smem_d I c X S ∧ M.TransitiveSet X ∧
      ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a)
    (capture : ∀ i u c X S, Rd_entry_d i u H → Rd_entry_d i c Q → Smem_d I c X S →
      ∃ D f, KPair_d M u D f ∧ M.mem f X) :
    ∃ γ, M.mem γ η ∧ M.mem γ W ∧ M.IsOrdinal γ ∧
      ∀ i, M.mem i ω → ∃ g γ', It_map_d G o i g ∧ Rd_entry_d γ γ' g ∧ M.IsOrdinal γ' ∧
        ∀ u D f b x, Rd_entry_d i u H → KPair_d M u D f → Rd_entry_d b x f → M.mem x γ' := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [H,G,o].get i,fun _ => o⟩
  let φ : BinarySchema 3 := { code := closedₛ it_vec_bound_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i a : φ.denote ρ i a ↔ It_vec_bound_d o G H i a :=
    readₛ it_vec_bound_sat_l Z ((ρ.push i).push a) ..
  obtain_dep ⟨F,ff,rows⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := η) (by
    intro i hi
    obtain_dep ⟨c,ic⟩ := (diagram.model_domain i).mp hi
    obtain_dep ⟨X,S,m,tr,ranks⟩ := models i c ic
    obtain_dep ⟨u,_,iu⟩ := vectors.function.2.1 i hi
    obtain_dep ⟨D,f,p,fX⟩ := capture i u c X S iu ic m
    obtain_dep ⟨a,aX,r⟩ := ranks f fX
    obtain_dep ⟨V,hV,vr,fV⟩ := r.1
    obtain_dep ⟨g,hg⟩ := diagram.map_l Z (diagram.order.root_l Z zero i hi)
    obtain_dep ⟨β,βW,oβ,t,bt,lt⟩ := cofinal o i g hg z c W R X S oz ic mW.1.1 m.1.1 a aX (vr.ordinal_l hV)
    have βη := ZF.v_ordinal_height_l Z rank oβ βW
    refine ⟨β,βη,(sat i β).mpr ⟨g,t,u,D,f,hg,bt,iu,p,?_⟩⟩
    have map := diagram.elementary o i g z W R c X S hg oz ic mW.1 m.1
    have ot := map.ordinal_l Z hw (v_transitive_l I rank) tr mW m bt oβ
    intro b x bx
    obtain_dep ⟨D',f',p',_,_,vals⟩ := vectors.rows i u iu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    have xV := (rd_entry_transitive_l (vr.transitive_l tr hV) fV bx).2
    exact ot.transitive a lt x (vr.ordinal_height_l Z tr hV (vals b x bx).1 xV))
  obtain_dep ⟨A,rA⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  obtain_dep ⟨β,βη,upper⟩ := (reg.range_bounded_of_domain_mem Z I wη ff rA).exists_bound
  obtain_dep ⟨γ,γη,βγ⟩ := reg.isLimitOrdinal.2.2 β βη
  have ord := reg.isCardinal.1.mem γη
  have γW := ZF.v_ordinal_mem_l I Z rank γη
  refine ⟨γ,γη,γW,ord,fun i hi => ?_⟩
  obtain_dep ⟨a,_,ia⟩ := ff.2.2 i hi
  obtain_dep ⟨g,t,u,D,f,hg,ai,iu,p,read⟩ := (sat i a).mp (rows i a ia)
  have aγ := (upper a ((rA a).mpr ⟨i,ia⟩)).elim
    (fun eq => eq.symm ▸ βγ) (ord.transitive β βγ a)
  obtain_dep ⟨c,ic⟩ := (diagram.model_domain i).mp hi
  obtain_dep ⟨X,S,m,tr,_⟩ := models i c ic
  have map := diagram.elementary o i g z W R c X S hg oz ic mW.1 m.1
  obtain_dep ⟨γ',_,gg⟩ := map.1.1.2.2 γ γW
  have oγ' := map.ordinal_l Z hw (v_transitive_l I rank) tr mW m gg ord
  have tg := (Smap_d.member_l I Z hw mW m map ai gg).mp aγ
  refine_pack ⟨g,γ',hg,gg,oγ',fun v E h b x iv vEh bx => ?_⟩
  have e := (fn0_function_l kp vectors.function).1.2 i v u iv iu
  have same := (kpair_injective_l M (e ▸ vEh) p).2
  exact oγ'.transitive t tg x (read b x (same ▸ bx))

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_BranchVectorBound

section _merged_1_BranchVectorImage
/-! # 逐点下降关系的原始证书沿复制边传递 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_vnode_d / it_vnode_m (ω γ B u i f D) in M :=
  ⟪kpair0_sat_l(u,i,f) ∧ i ∈ ω ∧ Fn0_d(D,γ,f) ∧
    (∀ b ∈ D, b ∈ B ∧ i ∈ b) ∧ (∀ b ∈ B, i ∈ b → b ∈ D)⟫

set_predicate It_vedge_d / it_vedge_m (T B γ u v i j f g) in M :=
  ⟪kpair0_sat_l(u,j,f) ∧ kpair0_sat_l(v,i,g) ∧ i ∈ j ∧ rd_entry0_sat_l(i,j,T) ∧
    (∀ b ∈ B, j ∈ b → ∀ a ∈ γ, ∀ c ∈ γ, rd_entry0_sat_l(b,a,f) → rd_entry0_sat_l(b,c,g) → a ∈ c)⟫

private set_predicate It_vstrict_d / it_vstrict_m (C R θ F) in M :=
  ⟪∀ u ∈ C, ∀ v ∈ C, ∀ a ∈ θ, ∀ b ∈ θ,
    rd_entry0_sat_l(u,v,R) → rd_entry0_sat_l(u,a,F) → rd_entry0_sat_l(v,b,F) → a ∈ b⟫

private theorem it_vnode_delta_l {n} (ω γ B u i f D : Term n) : (it_vnode_m ω γ B u i f D).IsDelta0 :=
  .conj (kpair0_delta_l ..) (.conj (.mem ..) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..))))))

private theorem it_vedge_delta_l {n} (T B γ u v i j f g : Term n) : (it_vedge_m T B γ u v i j f g).IsDelta0 :=
  .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (.mem ..) (.conj (rd_entry0_delta_l ..)
    (.forallMem _ (.imp (.mem ..) (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))))))))))

private theorem it_vstrict_delta_l {n} (C R θ F : Term n) : (it_vstrict_m C R θ F).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))

section
variable (hE : Extensional M)

private set_predicate It_vlaw_d / it_vlaw_m (ω T B γ C R) in M using hE :=
  ⟪(∀ u i f D, It_vnode_d(ω,γ,B,u,i,f,D) → u ∈ C) ∧
    (∀ u v i j f g, u ∈ C → v ∈ C → It_vedge_d(T,B,γ,u,v,i,j,f,g) → rd_entry0_sat_l(u,v,R))⟫

end

/-- 相对载体只须读取实际存在于同一节点的支持、函数和比较参数。 -/
structure It_vlocal_d (X ω T B γ C R θ F : M.Domain) : Prop where
  admits : ∀ u i f D, M.mem u X → M.mem i X → M.mem f X → M.mem D X →
    It_vnode_d ω γ B u i f D → M.mem u C
  compare : ∀ u v i j f g, M.mem u C → M.mem v C → M.mem i X → M.mem j X → M.mem f X → M.mem g X →
    It_vedge_d T B γ u v i j f g → Rd_entry_d u v R
  function : Fn0_d C θ F
  strict : ∀ u v a b, Rd_entry_d u v R → Rd_entry_d u a F → Rd_entry_d v b F → M.mem a b

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 根中的全载体定律和严格秩，经原复制图在目标中仍可逐项使用。
    只有外层全称作相对化；用于读图与严格比较的矩阵是 Δ₀。 -/
theorem it_vector_image_l
    {ω c d X S Y V j T B γ C R θ F T' B' γ' C' R' θ' F' : M.Domain}
    (hw : M.IsOmega ω) (hx : M.TransitiveSet X) (hy : M.TransitiveSet Y)
    (mx : Smem_d I c X S) (my : Smem_d I d Y V) (map : Smap_d I ω c d X Y j)
    (wX : M.mem ω X)
    (ht : Rd_entry_d T T' j) (hb : Rd_entry_d B B' j) (hγ : Rd_entry_d γ γ' j)
    (hc : Rd_entry_d C C' j) (hr : Rd_entry_d R R' j) (hθ : Rd_entry_d θ θ' j) (hf : Rd_entry_d F F' j)
    (carrier : ∀ u, M.mem u C ↔ It_vector_d ω γ B u)
    (rel : ∀ u v, Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v)
    (fn : Fn0_d C θ F)
    (strict : ∀ u v a b, Rd_entry_d u v R → Rd_entry_d u a F → Rd_entry_d v b F → M.mem a b) :
    It_vlocal_d Y ω T' B' γ' C' R' θ' F' := by
  obtain_dep ⟨z,hz⟩ := KP.exists_empty (ZF.modelsKP Z)
  have hwj := map.omega_l I Z hw hx hy mx my wX
  let nx : Nonempty {a // M.mem a X} := ⟨⟨ω,wX⟩⟩
  let ny : Nonempty {a // M.mem a Y} := ⟨⟨ω,map.1.1.output_mem_of_pairMember hwj⟩⟩
  have ex := rt_model_ext_l Z.1 hx nx
  have ey := rt_model_ext_l Z.1 hy ny
  let ρ : Env M 6 := ⟨fun i => [ω,T,B,γ,C,R].get i,fun _ => ω⟩
  let η : Env M 6 := ⟨fun i => [ω,T',B',γ',C',R'].get i,fun _ => ω⟩
  have images i : Rd_entry_d (ρ.bound i) (η.bound i) j :=
    Fin.cases hwj (Fin.cases ht (Fin.cases hb (Fin.cases hγ (Fin.cases hc (Fin.cases hr (fun i => Fin.elim0 i)))))) i
  let ξ : Env (rt_model_l X nx) 6 := ⟨fun i => ⟨ρ.bound i,map.1.1.input_mem_of_pairMember (images i)⟩,fun _ => ⟨ω,wX⟩⟩
  let ζ : Env (rt_model_l Y ny) 6 := ⟨fun i => ⟨η.bound i,map.1.1.output_mem_of_pairMember (images i)⟩,
    fun _ => ⟨ω,map.1.1.output_mem_of_pairMember hwj⟩⟩
  let φ := it_vlaw_m (.bound (0 : Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have move := spred_source_l I Z hw ⟨c,S,d,V,mx.empty_pred_l I hz,my.empty_pred_l I hz,map⟩ nx ny φ
    (it_vlaw_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ξ ζ images
  have shapes {U} (ht : M.TransitiveSet U) (n : Nonempty {a // M.mem a U})
      (ω γ B u i f D : (rt_model_l U n).Domain) :
      It_vnode_d ω γ B u i f D ↔ It_vnode_d ω.val γ.val B.val u.val i.val f.val D.val := by
    let q : Env (rt_model_l U n) 7 := ⟨fun k => [ω,γ,B,u,i,f,D].get k,fun _ => ω⟩
    exact (it_vnode_sat_l (rt_model_ext_l Z.1 ht n) q ..).symm.trans
      ((rt_model_delta_l ht n (it_vnode_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6)) q).trans (it_vnode_sat_l Z.1 _ ..))
  have edges {U} (ht : M.TransitiveSet U) (n : Nonempty {a // M.mem a U})
      (T B γ u v i j f g : (rt_model_l U n).Domain) :
      It_vedge_d T B γ u v i j f g ↔ It_vedge_d T.val B.val γ.val u.val v.val i.val j.val f.val g.val := by
    let q : Env (rt_model_l U n) 9 := ⟨fun k => [T,B,γ,u,v,i,j,f,g].get k,fun _ => T⟩
    exact (it_vedge_sat_l (rt_model_ext_l Z.1 ht n) q ..).symm.trans
      ((rt_model_delta_l ht n (it_vedge_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)) q).trans (it_vedge_sat_l Z.1 _ ..))
  have lawX : Formula.satisfies ξ φ := by
    apply (it_vlaw_sat_l ex ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
    constructor
    · intro u i f D h
      obtain_dep ⟨p,hi,hf,h₀,h₁⟩ := (shapes hx nx _ _ _ u i f D).mp h
      exact (carrier u.val).mpr ⟨i.val,f.val,D.val,p,hi,hf,
        fun b => ⟨h₀ b,fun ⟨bB,ib⟩ => h₁ b bB ib⟩⟩
    · intro u v i j f g uC vC h
      obtain_dep ⟨p,q,ij,ijT,lt⟩ := (edges hx nx _ _ _ u v i j f g).mp h
      obtain_dep ⟨j',f',D,p',_,ff,_⟩ := (carrier u.val).mp uC
      obtain_dep ⟨i',g',E,q',_,gg,_⟩ := (carrier v.val).mp vC
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M q q'
      exact (rt_entry_l hx nx Z.1 u v (ξ.bound 5)).mpr ((rel u.val v.val).mpr
        ⟨uC,vC,j.val,f.val,i.val,g.val,p,q,ij,ijT,
          fun b hb hj a c ba bc => lt b hb hj a (ff.bound_l ba).2 c (gg.bound_l bc).2 ba bc⟩)
  have lawY := (it_vlaw_sat_l ey ζ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp (move.mp lawX)
  have fn' := (map.function_l Z hw hx hy mx my hc hθ hf).mp fn
  let ρ' : Env M 4 := ⟨Fin.cases C (Fin.cases R (Fin.cases θ (fun _ => F))),fun _ => F⟩
  let η' : Env M 4 := ⟨Fin.cases C' (Fin.cases R' (Fin.cases θ' (fun _ => F'))),fun _ => F'⟩
  have trans := smap_delta_l I Z hw hx hy mx my map (it_vstrict_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (it_vstrict_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (it_vstrict_delta_l ..) ρ' η'
    (Fin.cases hc (Fin.cases hr (Fin.cases hθ (fun _ => hf))))
  have strict' := (it_vstrict_sat_l Z.1 η' (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    (trans.mp ((it_vstrict_sat_l Z.1 ρ' (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr
      (fun u _ v _ a _ b _ => strict u v a b)))
  refine ⟨?_,?_,fn',fun u v a b uv ua vb => strict' u (fn'.bound_l ua).1 v (fn'.bound_l vb).1
    a (fn'.bound_l ua).2 b (fn'.bound_l vb).2 uv ua vb⟩
  · intro u i f D hu hi hf hD h
    exact lawY.1 ⟨u,hu⟩ ⟨i,hi⟩ ⟨f,hf⟩ ⟨D,hD⟩ ((shapes hy ny _ _ _ _ _ _ _).mpr h)
  · intro u v i j f g uC vC hi hj hf hg h
    let u' : (rt_model_l Y ny).Domain := ⟨u,hy C' (map.1.1.output_mem_of_pairMember hc) u uC⟩
    let v' : (rt_model_l Y ny).Domain := ⟨v,hy C' (map.1.1.output_mem_of_pairMember hc) v vC⟩
    exact (rt_entry_l hy ny Z.1 u' v' (ζ.bound 5)).mp
      (lawY.2 u' v' ⟨i,hi⟩ ⟨j,hj⟩ ⟨f,hf⟩ ⟨g,hg⟩ uC vC ((edges hy ny _ _ _ _ _ _ _ _ _).mpr h))

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_BranchVectorImage

section _merged_2_BranchVectorDescent
/-! # 把各结点的实际枝函数送进同一个下降秩的像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_vvalue_d / it_vvalue_m (o G H F i a) in M using Z.1 :=
  ⟪∃ k u D f v E, it_map_sat_l(G,o,i,k) ∧ rd_entry0_sat_l(i,u,H) ∧ kpair0_sat_l(u,D,f) ∧
    kpair0_sat_l(v,i,f) ∧ rd_entry0_sat_l(F,E,k) ∧ rd_entry0_sat_l(v,a,E)⟫

/-- 同一根秩函数在每个实际复制结点求值，得到一张内部 `ω` 长的严格下降序数图。 -/
theorem it_vector_descent_l (CM : M.Models ZFC)
    {ω T Q G B δ H A o z W S τ P K γ C R θ F : M.Domain}
    (vectors : It_desc_vectors_d Z ω T Q G B δ H A) (diagram : It_diagram_d I ω ω T Q G)
    (root : Ep_source_d I ω ω K W S) (mW : Smem_d I z W S) (oz : Rd_entry_d o z Q)
    (cl : Ec_closed_d τ W) (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (tW : M.mem T W) (bW : M.mem B W)
    (cW : M.mem C W) (rW : M.mem R W) (θW : M.mem θ W) (fW : M.mem F W)
    (ordθ : M.IsOrdinal θ) (rank : Fn0_d C θ F)
    (carrier : ∀ u, M.mem u C ↔ It_vector_d ω γ B u)
    (rel : ∀ u v, Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v)
    (strict : ∀ u v a b, Rd_entry_d u v R → Rd_entry_d u a F → Rd_entry_d v b F → M.mem a b)
    (nodes : ∀ i c, Rd_entry_d i c Q → ∃ X R K, Smem_d I c X R ∧ Ep_source_d I ω ω K X R ∧ Ec_closed_d τ X)
    (bounds : ∀ i, M.mem i ω → ∃ k γ', It_map_d G o i k ∧ Rd_entry_d γ γ' k ∧ M.IsOrdinal γ' ∧
      ∀ u D f b x, Rd_entry_d i u H → KPair_d M u D f → Rd_entry_d b x f → M.mem x γ') :
    ∃ D, It_ordinal_desc_d ω Q G D := by
  let kp := ZF.modelsKP Z
  have hw := root.omega
  have tr := root.transitive
  let ρ : Env M 4 := ⟨fun i => [F,H,G,o].get i,fun _ => ω⟩
  let φ : BinarySchema 4 := { code := closedₛ it_vvalue_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i a : φ.denote ρ i a ↔ It_vvalue_d o G H F i a := readₛ it_vvalue_sat_l Z ((ρ.push i).push a) ..
  have data i (hi : M.mem i ω) : ∃ c X S K k T' γ' C' R' θ' F' u D f v,
      Rd_entry_d i c Q ∧ Smem_d I c X S ∧ Ep_source_d I ω ω K X S ∧ Ec_closed_d τ X ∧
      It_map_d G o i k ∧ Rd_entry_d T T' k ∧ Rd_entry_d γ γ' k ∧ Rd_entry_d F F' k ∧
      M.IsOrdinal θ' ∧ It_vlocal_d X ω T' B γ' C' R' θ' F' ∧
      Rd_entry_d i u H ∧ KPair_d M u D f ∧ KPair_d M v i f ∧ M.mem v X ∧ M.mem v C' ∧
      M.mem D X ∧ M.mem f X ∧ Fn0_d D γ' f ∧
      (∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b) ∧
      ∀ a, It_vvalue_d o G H F i a ↔ Rd_entry_d v a F' := by
    obtain_dep ⟨c,ic⟩ := (diagram.model_domain i).mp hi
    obtain_dep ⟨X,S,K,m,src,closed⟩ := nodes i c ic
    obtain_dep ⟨k,γ',ik,jγ,_,values⟩ := bounds i hi
    have map := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    obtain_dep ⟨T',_,jT⟩ := map.1.1.2.2 T tW
    obtain_dep ⟨C',_,jC⟩ := map.1.1.2.2 C cW
    obtain_dep ⟨R',_,jR⟩ := map.1.1.2.2 R rW
    obtain_dep ⟨θ',_,jθ⟩ := map.1.1.2.2 θ θW
    obtain_dep ⟨F',_,jF⟩ := map.1.1.2.2 F fW
    have jB := ec_real_family_fixed_l Z root cl mW m src.transitive map power size bW
      (fun b hb => ((vectors.bad b).mp hb).1.subset)
    have law := it_vector_image_l Z hw tr src.transitive mW m map root.omega_mem
      jT jB jγ jC jR jθ jF carrier rel rank strict
    have θord := map.ordinal_l Z hw tr src.transitive mW m jθ ordθ
    obtain_dep ⟨u,_,iu⟩ := vectors.function.2.1 i hi
    obtain_dep ⟨D,f,up,ff,dom,fx⟩ := vectors.capture_l Z CM diagram ic m src closed power size iu
    have dx := sc_function_domain_mem_l Z hw src.transitive m src.theory fx ff
    have ix := src.transitive ω src.omega_mem i hi
    obtain_dep ⟨v,vx,vp⟩ := (src.algebra_l kp).kpair_l ix fx
    have fγ := ff.retarget_l (fun b x bx => values u D f b x iu up bx)
    have vc := law.admits v i f D vx ix fx dx
      ⟨vp,hi,fγ,fun b h => (dom b).mp h,fun b h h' => (dom b).mpr ⟨h,h'⟩⟩
    refine_pack ⟨c,X,S,K,k,T',γ',C',R',θ',F',u,D,f,v,ic,m,src,closed,ik,jT,jγ,jF,
      θord,law,iu,up,vp,vx,vc,dx,fx,fγ,dom,fun a => ⟨?_,fun va => ⟨k,u,D,f,v,F',ik,iu,up,vp,jF,va⟩⟩⟩
    rintro ⟨k',u',D',f',v',E',ik',iu',pu',pv',jE',va⟩
    have ek := diagram.map_unique_l Z ik' ik
    subst k'
    have eu := (fn0_function_l kp vectors.function).1.2 i u' u iu' iu
    subst u'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu' up
    have ev := kpair_unique_l M Z.1 pv' vp
    have eF := map.1.1.1.2 F E' F' jE' jF
    exact ev ▸ eF ▸ va
  obtain_dep ⟨Θ,D,dD,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (by
    intro i hi
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_,_,_,_,_,_,_,_,_,law,_,_,_,_,vc,_,_,_,_,value⟩ := data i hi
    obtain_dep ⟨a,_,va⟩ := law.function.2.1 v vc
    exact ⟨a,(sat i a).mpr ((value a).mpr va)⟩)
  refine ⟨D,⟨Θ,fn0_of_function_l kp dD⟩,?_,?_⟩
  · intro i a ia
    have hi := dD.input_mem_of_pairMember ia
    obtain_dep ⟨c,X,S,K,k,T',γ',C',R',θ',F',u,E,f,v,ic,m,src,_,ik,_,_,jF,ord,law,_,_,_,_,_,_,_,_,_,value⟩ := data i hi
    have va := (value a).mp ((sat i a).mp (read i a ia))
    have map := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    exact_pack ⟨ord.mem (law.function.bound_l va).2,c,X,S,ic,m.1.1,
      (rd_entry_transitive_l src.transitive (map.1.1.output_mem_of_pairMember jF) va).2⟩
  · intro i j g a b ij ig ia jb
    have hi := dD.input_mem_of_pairMember ia
    have hj := dD.input_mem_of_pairMember jb
    obtain_dep ⟨c,X,S,K,k,Tᵢ,γᵢ,Cᵢ,Rᵢ,θᵢ,Fᵢ,u,Dᵢ,f,v,ic,m,src,closed,ik,kT,kγ,kF,_,li,iu,pu,pv,vx,vc,
      dx,fx,ff,df,vi⟩ := data i hi
    obtain_dep ⟨d,Y,V,J,l,Tⱼ,γⱼ,Cⱼ,Rⱼ,θⱼ,Fⱼ,u',Dⱼ,h,w,jd,n,dst,_,jl,lT,lγ,lF,_,lj,ju,qu,qw,_,wc,
      dy,hy,fh,dh,wj⟩ := data j hj
    have map := diagram.elementary i j g c X S d Y V ig ic jd m.1 n.1
    have ki := diagram.elementary o i k z W _ c X S ik oz ic mW.1 m.1
    have ljmap := diagram.elementary o j l z W _ d Y V jl oz jd mW.1 n.1
    have va := (vi a).mp ((sat i a).mp (read i a ia))
    have wb := (wj b).mp ((sat j b).mp (read j b jb))
    obtain_dep ⟨t,_,at₀⟩ := map.1.1.2.2 a (rd_entry_transitive_l src.transitive
      (ki.1.1.output_mem_of_pairMember kF) va).2
    obtain_dep ⟨Dfix,sub,f',A',fy,_,jf,fn,lt⟩ := vectors.transport_l Z diagram ic jd m n dst.transitive
      src closed power size ij ig iu ju pu qu fx
    obtain_dep ⟨γ',_,gγ⟩ := map.1.1.2.2 γᵢ (ki.1.1.output_mem_of_pairMember kγ)
    have eγ := ljmap.1.1.1.2 γ γ' γⱼ
      (diagram.comp o i j k g l ik ig jl γ γᵢ γ' kγ gγ) lγ
    have fγ := (map.function_l Z hw src.transitive dst.transitive m n Dfix (eγ ▸ gγ) jf).mp ff
    obtain_dep ⟨v',vy,jv⟩ := map.1.1.2.2 v vx
    have ji := map.natural_l Z hw src.transitive dst.transitive m n src.omega_mem i hi
    have pv' := (Smap_d.kpair_l Z hw src.transitive dst.transitive m n map jv ji jf).mp pv
    have iy := dst.transitive ω dst.omega_mem i hi
    have jy := dst.transitive ω dst.omega_mem j hj
    have vC := lj.admits v' i f' Dᵢ vy iy fy (map.1.1.output_mem_of_pairMember Dfix)
      ⟨pv',hi,fγ,fun b h => (df b).mp h,fun b h h' => (df b).mpr ⟨h,h'⟩⟩
    have lnat := ljmap.natural_l Z hw tr dst.transitive mW n root.omega_mem
    have iT := (ljmap.entry_l Z hw tr dst.transitive mW n (lnat i hi) (lnat j hj) lT).mp
      (diagram.map_bound_l Z ig)
    have cmp := lj.compare w v' i j h f' wc vC iy jy hy fy
      ⟨qw,pv',ij,iT,fun b hb bj a _ c _ ba bc => by
        obtain_dep ⟨s,bs,as⟩ := lt b a ba
        exact (fn0_function_l kp fγ).1.2 b s c bs bc ▸ as⟩
    obtain_dep ⟨F₀,_,jF⟩ := map.1.1.2.2 Fᵢ (ki.1.1.output_mem_of_pairMember kF)
    have eqF := ljmap.1.1.1.2 F F₀ Fⱼ (diagram.comp o i j k g l ik ig jl F Fᵢ F₀ kF jF) lF
    have vt := (map.entry_l Z hw src.transitive dst.transitive m n jv at₀ (eqF ▸ jF)).mp va
    exact ⟨t,at₀,lj.strict w v' b t cmp wb vt⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_2_BranchVectorDescent
