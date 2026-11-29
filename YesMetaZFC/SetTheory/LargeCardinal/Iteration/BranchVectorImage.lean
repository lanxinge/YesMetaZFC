import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorCardinal
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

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
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨z,hz⟩ := KP.exists_empty (ZF.modelsKP Z)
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
      obtain ⟨p,hi,hf,h₀,h₁⟩ := (shapes hx nx _ _ _ u i f D).mp h
      exact (carrier u.val).mpr ⟨i.val,f.val,D.val,p,hi,hf,
        fun b => ⟨h₀ b,fun ⟨bB,ib⟩ => h₁ b bB ib⟩⟩
    · intro u v i j f g uC vC h
      obtain ⟨p,q,ij,ijT,lt⟩ := (edges hx nx _ _ _ u v i j f g).mp h
      obtain ⟨j',f',D,p',_,ff,_⟩ := (carrier u.val).mp uC
      obtain ⟨i',g',E,q',_,gg,_⟩ := (carrier v.val).mp vC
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
