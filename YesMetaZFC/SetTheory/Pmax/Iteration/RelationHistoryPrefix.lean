import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryUnion

/-! # 给定双行迭代史的实际序数前缀 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem il_order_prefix_l {α T β : M.Domain} (order : It_order_d α T) (o : M.IsOrdinal β)
    (sub : M.MemberSubset β α) : ∃ U, It_order_d β U ∧ M.MemberSubset U T ∧
    ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β := by
  let φ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (.existsE (kpair0_m (.bound 2) .newest (.bound 1)))}
  let ρ : Env M 1 := ⟨fun _ => β,fun _ => β⟩
  have test p : φ.denote ρ p ↔ ∃ j, M.mem j β ∧ ∃ i, KPair_d M p i j := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]
    rfl
  obtain ⟨U,sep⟩ := ZF.separation_exists_d Z φ ρ T
  have inc : M.MemberSubset U T := fun x hx => ((sep x).mp hx).1
  have read i j : Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β := by
    refine ⟨fun ⟨p,hp,pu⟩ => ?_,fun ⟨⟨p,hp,pt⟩,hj⟩ => ⟨p,hp,(sep p).mpr ⟨pt,(test p).mpr ⟨j,hj,i,hp⟩⟩⟩⟩
    obtain ⟨j',hj',i',hi'⟩ := (test p).mp ((sep p).mp pu).2
    exact ⟨⟨p,hp,inc p pu⟩,(kpair_injective_l M hi' hp).2 ▸ hj'⟩
  have below i j (ij : Rd_entry_d i j T) (hj : M.mem j β) : M.mem i β :=
    (order.forward i j ij).elim (fun e => e.symm ▸ hj) (o.transitive j hj i)
  refine ⟨U,⟨o,fun p hp => order.relation p (inc p hp),fun i j ij =>
    ⟨below i j ((read i j).mp ij).1 ((read i j).mp ij).2,((read i j).mp ij).2⟩,
    fun i hi => (read i i).mpr ⟨order.refl i (sub i hi),hi⟩,?_,fun i j ij => order.forward i j ((read i j).mp ij).1,?_,?_,?_⟩,inc,read⟩
  · intro i j k ij jk
    exact (read i k).mpr ⟨order.trans i j k ((read i j).mp ij).1 ((read j k).mp jk).1,((read j k).mp jk).2⟩
  · intro i j k ik jk
    obtain ⟨a,hk⟩ := (read i k).mp ik
    have b := ((read j k).mp jk).1
    exact (order.chain i j k a b).imp (fun ij => (read i j).mpr ⟨ij,below j k b hk⟩)
      (fun ji => (read j i).mpr ⟨ji,below i k a hk⟩)
  · intro i j hj hs
    obtain ⟨k,kj,pred⟩ := order.predecessor i j (sub j hj) hs
    have kb := o.transitive j hj k kj
    exact ⟨k,kj,fun l => (read l j).trans ((and_iff_left hj).trans ((pred l).trans
      (or_congr Iff.rfl (((read l k).trans (and_iff_left kb)).symm))))⟩
  · intro δ hδ hl i hi
    obtain ⟨j,jδ,jδ',jhi⟩ := order.cofinal δ (sub δ hδ) hl i hi
    exact ⟨j,jδ,(read j δ).mpr ⟨jδ',hδ⟩,jhi⟩

theorem il_table_prefix_l {A B U : M.Domain} (fn : M.IsSetFunction I A) (dom : M.IsDomainOf I B A)
    (inside : M.MemberSubset U B) : ∃ Q, M.IsSetFunction I Q ∧ M.IsDomainOf I U Q ∧ M.MemberSubset Q A ∧
      ∀ x y, Rd_entry_d x y Q ↔ M.mem x U ∧ Rd_entry_d x y A := by
  obtain ⟨Q,r⟩ := ZF.exists_restriction Z I A U
  have qf : M.IsSetFunction I Q := ⟨r.1,fun x y z xy xz => fn.2 x y z ((r.2 x y).mp xy).2 ((r.2 x z).mp xz).2⟩
  have qd : M.IsDomainOf I U Q := fun x => ⟨fun hx => by
    obtain ⟨y,xy⟩ := (dom x).mp (inside x hx)
    exact ⟨y,(r.2 x y).mpr ⟨hx,xy⟩⟩,fun ⟨y,xy⟩ => ((r.2 x y).mp xy).1⟩
  have sub p (hp : M.mem p Q) : M.mem p A := by
    obtain ⟨x,y,pair⟩ := r.1 p hp
    obtain ⟨q,s,hq⟩ := ((r.2 x y).mp ⟨p,pair,hp⟩).2
    exact kpair_unique_l M Z.1 s pair ▸ hq
  exact ⟨Q,qf,qd,sub,r.2⟩

/-- 限制结构码表和全部初等图。新表中的旧箭头逐项就是输入史的箭头。 -/
theorem il_diagram_prefix_l {ω α T Q G β U : M.Domain} (h : It_diagram_d I ω α T Q G)
    (inside : M.MemberSubset β α) (order : It_order_d β U) (sub : M.MemberSubset U T)
    (read : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β) :
    ∃ Q' G', It_diagram_d I ω β U Q' G' ∧ M.MemberSubset Q' Q ∧ M.MemberSubset G' G ∧
      (∀ i x, Rd_entry_d i x Q' ↔ M.mem i β ∧ Rd_entry_d i x Q) ∧
      ∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
  obtain ⟨Q',qf,qd,qs,qt⟩ := il_table_prefix_l Z h.model_function h.model_domain inside
  obtain ⟨G',gf,gd,gs,gt⟩ := il_table_prefix_l Z h.map_function h.map_domain sub
  have arrow i j f : It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨p,pair,pf⟩
      obtain ⟨hp,hf⟩ := (gt p f).mp pf
      exact ⟨((read i j).mp ⟨p,pair,hp⟩).2,p,pair,hf⟩
    · rintro ⟨hj,hf⟩
      obtain ⟨p,pair,pf⟩ := hf
      obtain ⟨q,qp,hq⟩ := (read i j).mpr ⟨h.map_bound_l Z ⟨p,pair,pf⟩,hj⟩
      exact ⟨p,pair,(gt p f).mpr ⟨kpair_unique_l M Z.1 qp pair ▸ hq,pf⟩⟩
  refine ⟨Q',G',⟨order,qf,qd,fun i x ix => h.models i x ((qt i x).mp ix).2,gf,gd,?_,?_,?_⟩,qs,gs,qt,arrow⟩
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
  obtain ⟨U,order,sub,read⟩ := il_order_prefix_l Z small.order o inside
  obtain ⟨Q₀,G₀,s,qs,gs,qt,gt⟩ := il_diagram_prefix_l Z small inside order sub read
  obtain ⟨Q₁,G₁,l,qs',gs',qt',gt'⟩ := il_diagram_prefix_l Z large inside order sub read
  obtain ⟨A₀,af,ad,as,at₀⟩ := il_table_prefix_l Z pair.marker pair.marker_domain inside
  obtain ⟨F₀,ff,fd,fs,ft⟩ := il_table_prefix_l Z pair.factor pair.factor_domain inside
  have p : Il_pair_rows_d I β Q₀ G₀ Q₁ G₁ A₀ F₀ := by
    refine ⟨af,ad,ff,fd,?_,?_,?_⟩
    · intro i m f c X R d Y S im if₀ ic id mx my
      exact pair.row i m f c X R d Y S ((at₀ i m).mp im).2 ((ft i f).mp if₀).2
        ((qt i c).mp ic).2 ((qt' i d).mp id).2 mx my
    · intro i j g m n ig im jn
      exact pair.marker_move i j g m n ((gt' i j g).mp ig).2 ((at₀ i m).mp im).2 ((at₀ j n).mp jn).2
    · intro i j g k f f' ig ik if₀ jf x y a b xy xa ab
      exact pair.commute i j g k f f' ((gt i j g).mp ig).2 ((gt' i j k).mp ik).2
        ((ft i f).mp if₀).2 ((ft j f').mp jf).2 x y a b xy xa ab
  let v : Fin 8 → M.Domain := fun i => [β,U,Q₀,G₀,Q₁,G₁,A₀,F₀].get i
  obtain ⟨r,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  refine ⟨r,v,code,rfl,⟨inside,read,s,l,p⟩,?_,fun i x => ⟨qt i x,qt' i x,at₀ i x,ft i x⟩,
    fun i j f => ⟨gt i j f,gt' i j f⟩⟩
  exact Fin.cases qs (Fin.cases gs (Fin.cases qs' (Fin.cases gs' (Fin.cases as
    (Fin.cases fs (fun i => Fin.elim0 i))))))

end YesMetaZFC.SetTheory.Pmax
