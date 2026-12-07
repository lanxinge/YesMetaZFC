import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryUnion
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax

section _merged_0_RelationHistoryPrefix
/-! # 给定双行迭代史的实际序数前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem il_order_prefix_l {α T β : M.Domain} (order : It_order_d α T) (o : M.IsOrdinal β)
    (sub : M.MemberSubset β α) : ∃ U, It_order_d β U ∧ M.MemberSubset U T ∧
    ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β := by
  let φ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (.existsE (kpair0_m (.bound 2) .newest (.bound 1)))}
  let ρ : Env M 1 := ⟨fun _ => β,fun _ => β⟩
  have test p : φ.denote ρ p ↔ ∃ j, M.mem j β ∧ ∃ i, KPair_d M p i j := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨U,sep⟩ := ZF.separation_exists_d Z φ ρ T
  have inc : M.MemberSubset U T := fun x hx => ((sep x).mp hx).1
  have read i j : Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β := by
    refine ⟨fun ⟨p,hp,pu⟩ => ?_,fun ⟨⟨p,hp,pt⟩,hj⟩ => ⟨p,hp,(sep p).mpr ⟨pt,(test p).mpr ⟨j,hj,i,hp⟩⟩⟩⟩
    obtain_dep ⟨j',hj',i',hi'⟩ := (test p).mp ((sep p).mp pu).2
    exact ⟨⟨p,hp,inc p pu⟩,(kpair_injective_l M hi' hp).2 ▸ hj'⟩
  have below i j (ij : Rd_entry_d i j T) (hj : M.mem j β) : M.mem i β :=
    (order.forward i j ij).elim (fun e => e.symm ▸ hj) (o.transitive j hj i)
  refine ⟨U,⟨o,fun p hp => order.relation p (inc p hp),fun i j ij =>
    ⟨below i j ((read i j).mp ij).1 ((read i j).mp ij).2,((read i j).mp ij).2⟩,
    fun i hi => (read i i).mpr ⟨order.refl i (sub i hi),hi⟩,?_,fun i j ij => order.forward i j ((read i j).mp ij).1,?_,?_,?_⟩,inc,read⟩
  · intro i j k ij jk
    exact (read i k).mpr ⟨order.trans i j k ((read i j).mp ij).1 ((read j k).mp jk).1,((read j k).mp jk).2⟩
  · intro i j k ik jk
    obtain_dep ⟨a,hk⟩ := (read i k).mp ik
    have b := ((read j k).mp jk).1
    exact (order.chain i j k a b).imp (fun ij => (read i j).mpr ⟨ij,below j k b hk⟩)
      (fun ji => (read j i).mpr ⟨ji,below i k a hk⟩)
  · intro i j hj hs
    obtain_dep ⟨k,kj,pred⟩ := order.predecessor i j (sub j hj) hs
    have kb := o.transitive j hj k kj
    exact ⟨k,kj,fun l => (read l j).trans ((and_iff_left hj).trans ((pred l).trans
      (or_congr Iff.rfl (((read l k).trans (and_iff_left kb)).symm))))⟩
  · intro δ hδ hl i hi
    obtain_dep ⟨j,jδ,jδ',jhi⟩ := order.cofinal δ (sub δ hδ) hl i hi
    exact ⟨j,jδ,(read j δ).mpr ⟨jδ',hδ⟩,jhi⟩

theorem il_table_prefix_l {A B U : M.Domain} (fn : M.IsSetFunction I A) (dom : M.IsDomainOf I B A)
    (inside : M.MemberSubset U B) : ∃ Q, M.IsSetFunction I Q ∧ M.IsDomainOf I U Q ∧ M.MemberSubset Q A ∧
      ∀ x y, Rd_entry_d x y Q ↔ M.mem x U ∧ Rd_entry_d x y A := by
  obtain_dep ⟨Q,r⟩ := ZF.exists_restriction Z I A U
  have qf : M.IsSetFunction I Q := ⟨r.1,fun x y z xy xz => fn.2 x y z ((r.2 x y).mp xy).2 ((r.2 x z).mp xz).2⟩
  have qd : M.IsDomainOf I U Q := fun x => ⟨fun hx => by
    obtain_dep ⟨y,xy⟩ := (dom x).mp (inside x hx)
    exact ⟨y,(r.2 x y).mpr ⟨hx,xy⟩⟩,fun ⟨y,xy⟩ => ((r.2 x y).mp xy).1⟩
  have sub p (hp : M.mem p Q) : M.mem p A := by
    obtain_dep ⟨x,y,pair⟩ := r.1 p hp
    obtain_dep ⟨q,s,hq⟩ := ((r.2 x y).mp ⟨p,pair,hp⟩).2
    exact kpair_unique_l M Z.1 s pair ▸ hq
  exact ⟨Q,qf,qd,sub,r.2⟩

/-- 限制结构码表和全部初等图。新表中的旧箭头逐项就是输入史的箭头。 -/
theorem il_diagram_prefix_l {ω α T Q G β U : M.Domain} (h : It_diagram_d I ω α T Q G)
    (inside : M.MemberSubset β α) (order : It_order_d β U) (sub : M.MemberSubset U T)
    (read : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) :
    ∃ Q' G', It_diagram_d I ω β U Q' G' ∧ M.MemberSubset Q' Q ∧ M.MemberSubset G' G ∧
      (∀ i x, Rd_entry_d i x Q' ↔ M.mem i β ∧ Rd_entry_d i x Q) ∧
      ∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
  obtain_dep ⟨Q',qf,qd,qs,qt⟩ := il_table_prefix_l Z h.model_function h.model_domain inside
  obtain_dep ⟨G',gf,gd,gs,gt⟩ := il_table_prefix_l Z h.map_function h.map_domain sub
  have arrow i j f : It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨p,pair,pf⟩
      obtain_dep ⟨hp,hf⟩ := (gt p f).mp pf
      exact ⟨((read i j).mp ⟨p,pair,hp⟩).2,p,pair,hf⟩
    · rintro ⟨hj,hf⟩
      obtain_dep ⟨p,pair,pf⟩ := hf
      obtain_dep ⟨q,qp,hq⟩ := (read i j).mpr ⟨h.map_bound_l Z ⟨p,pair,pf⟩,hj⟩
      exact ⟨p,pair,(gt p f).mpr ⟨kpair_unique_l M Z.1 qp pair ▸ hq,pf⟩⟩
  refine_pack ⟨Q',G',⟨order,qf,qd,fun i x ix => h.models i x ((qt i x).mp ix).2,gf,gd,?_,?_,?_⟩,qs,gs,qt,arrow⟩
  · intro i j f c X R d Y S f' ic jd mx my
    exact h.elementary i j f c X R d Y S ((arrow i j f).mp f').2 ((qt i c).mp ic).2 ((qt j d).mp jd).2 mx my
  · intro i f hf x y xy
    exact h.identity i f ((arrow i i f).mp hf).2 x y xy
  · intro i j k f g p hf hg hp x y z xy yz
    exact h.comp i j k f g p ((arrow i j f).mp hf).2 ((arrow j k g).mp hg).2 ((arrow i k p).mp hp).2 x y z xy yz

/-- 给定两份原图及其比较，限制到任意序数初段并打包实际前缀。 -/
theorem il_pair_prefix_l {ω α T Q G Q' G' A F β : M.Domain}
    (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (pair : Il_pair_rows_d I α Q G Q' G' A F) (o : M.IsOrdinal β) (inside : M.MemberSubset β α) :
    ∃ r, ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ v 0 = β ∧ Il_frame_d I ω α T v ∧
      (∀ a : Fin 6, M.MemberSubset (v (Fin.natAdd 2 a)) ([Q,G,Q',G',A,F].get a)) ∧
      (∀ i x, (Rd_entry_d i x (v 2) ↔ M.mem i β ∧ Rd_entry_d i x Q) ∧
        (Rd_entry_d i x (v 4) ↔ M.mem i β ∧ Rd_entry_d i x Q') ∧
        (Rd_entry_d i x (v 6) ↔ M.mem i β ∧ Rd_entry_d i x A) ∧
        (Rd_entry_d i x (v 7) ↔ M.mem i β ∧ Rd_entry_d i x F)) ∧
      ∀ i j f, (It_map_d (v 3) i j f ↔ M.mem j β ∧ It_map_d G i j f) ∧
        (It_map_d (v 5) i j f ↔ M.mem j β ∧ It_map_d G' i j f) := by
  obtain_dep ⟨U,order,sub,read⟩ := il_order_prefix_l Z small.order o inside
  obtain_dep ⟨Q₀,G₀,s,qs,gs,qt,gt⟩ := il_diagram_prefix_l Z small inside order sub read
  obtain_dep ⟨Q₁,G₁,l,qs',gs',qt',gt'⟩ := il_diagram_prefix_l Z large inside order sub read
  obtain_dep ⟨A₀,af,ad,as,at₀⟩ := il_table_prefix_l Z pair.marker pair.marker_domain inside
  obtain_dep ⟨F₀,ff,fd,fs,ft⟩ := il_table_prefix_l Z pair.factor pair.factor_domain inside
  have p : Il_pair_rows_d I β Q₀ G₀ Q₁ G₁ A₀ F₀ := by
    refine_pack ⟨af,ad,ff,fd,?_,?_,?_⟩
    · intro i m f c X R d Y S im if₀ ic id mx my
      exact pair.row i m f c X R d Y S ((at₀ i m).mp im).2 ((ft i f).mp if₀).2
        ((qt i c).mp ic).2 ((qt' i d).mp id).2 mx my
    · intro i j g m n ig im jn
      exact pair.marker_move i j g m n ((gt' i j g).mp ig).2 ((at₀ i m).mp im).2 ((at₀ j n).mp jn).2
    · intro i j g k f f' ig ik if₀ jf x y a b xy xa ab
      exact pair.commute i j g k f f' ((gt i j g).mp ig).2 ((gt' i j k).mp ik).2
        ((ft i f).mp if₀).2 ((ft j f').mp jf).2 x y a b xy xa ab
  let v : Fin 8 → M.Domain := fun i => [β,U,Q₀,G₀,Q₁,G₁,A₀,F₀].get i
  obtain_dep ⟨r,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  refine_pack ⟨r,v,code,rfl,⟨inside,read,s,l,p⟩,?_,fun i x => ⟨qt i x,qt' i x,at₀ i x,ft i x⟩,
    fun i j f => ⟨gt i j f,gt' i j f⟩⟩
  exact Fin.cases qs (Fin.cases gs (Fin.cases qs' (Fin.cases gs' (Fin.cases as
    (Fin.cases fs (fun i => Fin.elim0 i))))))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryPrefix

section _merged_1_RelationHistoryInput
/-! # 固定输入迭代的实际滤子表与极限覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 后继滤子由原表给定。临界序数与理想沿小行的原根箭头读取。 -/
set_predicate Il_input_successors_d / il_input_successors_m (ω α Q G z κ₀ J₀ H) in M using Z, I, Z.1 :=
  ⟪esp_function(H) ∧ ∀ i k, i ∈ α → Formula.satisfies_isSuccessor_iff(i,k) →
    ∃ u, rd_entry0_sat_l(i,u,H) ∧
    ∀ p κ J c X R a B V j,
      It_map_d(G,z,k,p) → rd_entry0_sat_l(κ₀,κ,p) → rd_entry0_sat_l(J₀,J,p) →
      rd_entry0_sat_l(k,c,Q) → Smdl_d(c,X,R) → rd_entry0_sat_l(i,a,Q) → Smdl_d(a,B,V) →
      It_map_d(G,k,i,j) → Il_succ_d(ω,c,X,R,κ,J,u,a,B,V,j)⟫

/-- 极限组件只记录原箭头的满覆盖。腿的函数图及交换律从原图恢复。 -/
set_predicate Il_input_limits_d / il_input_limits_m (α Q G) in M using Z, I, Z.1 :=
  ⟪∀ i a B V, i ∈ α → KP.limit0_sat_l(i) → rd_entry0_sat_l(i,a,Q) → Smdl_d(a,B,V) →
    ∀ y ∈ B, ∃ k ∈ i, ∃ f x, It_map_d(G,k,i,f) ∧ rd_entry0_sat_l(x,y,f)⟫

/-- 同一原图的所有极限腿通过替换收集。在任意已给实际前缀上使用原腿，得到完整极限锥。 -/
theorem il_input_limit_l {ω α T Q G i A B c X R : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T)
    (limits : Il_input_limits_d Z α Q G)
    (hi : M.mem i α) (li : M.IsLimitOrdinal i) (ic : Rd_entry_d i c Q) (mx : Smdl_d I c X R)
    (models : ∀ k a, Rd_entry_d k a A → Rd_entry_d k a Q)
    (maps : ∀ k j f, It_map_d B k j f → It_map_d G k j f) :
    ∃ P, It_cone_d I ω i A B c X R P ∧
      ∀ k f, Rd_entry_d k f P ↔ M.mem k i ∧ It_map_d G k i f := by
  obtain_dep ⟨U,range⟩ := ZF.exists_range_of_setFunction Z I diag.map_function diag.map_domain
  let ρ : Env M 2 := ⟨Fin.cases G (fun _ => i),fun _ => G⟩
  let φ : BinarySchema 2 := {code := closedₛ it_map_m (.bound 2) (.bound 1) (.bound 3) .newest}
  have read k f : φ.denote ρ k f ↔ It_map_d G k i f := by
    simp only [φ,schema_eval,it_map_sat_l Z.1]
    rfl
  obtain_dep ⟨P,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := i) (target := U)
    (fun k hk => (diag.map_l Z (linear k i hi hk)).imp fun f h => (read k f).mpr h)
    (fun k _ f g hf hg => diag.map_unique_l Z ((read k f).mp hf) ((read k g).mp hg))
    (fun k f _ h => by
      obtain_dep ⟨p,_,pf⟩ := (read k f).mp h
      exact (range f).mpr ⟨p,pf⟩)
  have leg k f : Rd_entry_d k f P ↔ M.mem k i ∧ It_map_d G k i f :=
    (rows k f).trans (and_congr_right fun _ => read k f)
  refine ⟨P,⟨⟨mx,fn.1,fn.2.1,?_,?_⟩,?_⟩,leg⟩
  · intro k f a Y S kf ka my
    exact diag.elementary k i f a Y S c X R ((leg k f).mp kf).2 (models k a ka) ic my mx
  · intro k j f u v kf ku jv x y z xy yz
    exact diag.comp k j i f v u (maps k j f kf) ((leg j v).mp jv).2 ((leg k u).mp ku).2 x y z xy yz
  · intro y hy
    obtain_dep ⟨k,hk,f,x,kf,xy⟩ := limits i c X R hi li ic mx y hy
    exact ⟨k,f,x,(leg k f).mpr ⟨hk,kf⟩,xy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryInput
