import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

section _merged_0_RelationHistoryRecursionRead
/-! # 从实际递归前缀读写原模型图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {ω γ T Q G V z κ J c m D α H : M.Domain}

/-- 递归值读出的阶段由实际定义域唯一决定。旧列包含和新边证书随同一记录返回。 -/
theorem il_lift_read_l (seq : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H α)
    {i r : M.Domain} (ir : Rd_entry_d i r H) :
    ∃ P, M.IsRestrictionOf I P H i ∧ ∃ v : Fin 8 → M.Domain, Il_lift_row_d Z ω T Q G i r v ∧
      (∀ j s, Rd_entry_d j s P → ∀ u : Fin 8 → M.Domain, Rt_tuple_d u s →
        ∀ a : Fin 6, M.MemberSubset (u (Fin.natAdd 2 a)) (v (Fin.natAdd 2 a))) ∧
      (i = z → Il_lift_root_d z c m D v) ∧
      (∀ k, M.SuccessorOf i k → Il_lift_succ_d Z ω z κ J V i k v) ∧
      (M.IsLimitOrdinal i → Il_lift_lim_d Z i v) := by
  have hi := (seq.1.2.2 i).mpr ⟨r,ir⟩
  obtain_dep ⟨P,rest,j,jγ,oj,fp,dp,v,row,keep,root,succ,lim⟩ := seq.2 i hi r ir
  have eq := Z.1.eq_of_same_members j i (fun x => (dp x).trans ((seq.1.restriction hi rest).2.2 x).symm)
  subst j
  exact_pack ⟨P,rest,v,row,fun j s js u us => keep j s js u us,root,succ,lim⟩

/-- 已服从递归规则的任意初段自动给出实际历史。所有早期记录仍逐项等于固定输入的对应限制。 -/
theorem il_lift_prefix_l (fixed : It_diagram_d I ω γ T Q G) (inside : M.MemberSubset α γ)
    (seq : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H α) :
    Il_input_prefix_d Z ω T Q G α H := by
  obtain_dep ⟨U,order,sub,ord⟩ := il_order_prefix_l Z fixed.order seq.1.1 inside
  obtain_dep ⟨A,B,small,_,_,mdl,maps⟩ := il_diagram_prefix_l Z fixed inside order sub ord
  refine_pack ⟨U,A,B,small,⟨seq.1.2.1,seq.1.2.2,?_,?_⟩,fun i j => (ord i j).trans and_comm,mdl,maps⟩
  · intro i r ir
    obtain_dep ⟨P,rest,v,⟨code,len,⟨sm,lg,pair⟩,cmp,rows,arrows⟩,_,_,_,_⟩ := il_lift_read_l Z seq ir
    have hi := (seq.1.2.2 i).mpr ⟨r,ir⟩
    have inc j (hj : M.mem j (v 0)) : M.mem j α :=
      ((len j).mp hj).elim (seq.1.1.transitive i hi j)
        (fun h => (Z.1.eq_of_same_members j i h).symm ▸ hi)
    exact_pack ⟨v,code,len,⟨inc,fun j k => (cmp j k).trans
      ((and_congr_right fun hk => ((ord j k).trans (and_iff_left (inc k hk))).symm).trans and_comm),sm,lg,pair⟩,
      fun j x => (rows j x).trans (and_congr_right fun hj => ((mdl j x).trans (and_iff_right (inc j hj))).symm),
      fun j k f => (arrows j k f).trans (and_congr_right fun hk => ((maps j k f).trans (and_iff_right (inc k hk))).symm)⟩
  · intro i j r s u v ij ir js cu cv
    obtain_dep ⟨P,rest,w,row,keep,_,_,_⟩ := il_lift_read_l Z seq js
    have eq := rt_tuple_inj_l row.1 cv
    exact eq ▸ keep i r ((rest.2 i r).mpr ⟨ij,ir⟩) u cu

end

/-- 将实际追加的最后一个记录写成递归算子的一步证书。 -/
theorem il_lift_write_l {ω γ T Q G V z κ J c m D i H H' r : M.Domain} {v : Fin 8 → M.Domain}
    (hi : M.mem i γ) (old : M.IsSequenceOfLength I H i)
    (pre : Il_input_prefix_d Z ω T Q G (v 0) H')
    (len : M.SuccessorOf (v 0) i) (code : Rt_tuple_d v r) (ir : Rd_entry_d i r H')
    (inc : M.MemberSubset H H')
    (root : i = z → Il_lift_root_d z c m D v)
    (succ : ∀ k, M.SuccessorOf i k → Il_lift_succ_d Z ω z κ J V i k v)
    (lim : M.IsLimitOrdinal i → Il_lift_lim_d Z i v) :
    Il_lift_next_d Z ω γ T Q G V z κ J c m D H r := by
  obtain_dep ⟨U,A,B,small,seq,order,mdl,maps⟩ := pre
  obtain_dep ⟨s,w,is,cs,e₀,e₁,e₂,e₃,fr,keep⟩ := seq.last_l Z small len
  have eq := seq.function.2 i s r is ir
  subst s
  have eq := rt_tuple_inj_l cs code
  subst w
  refine_pack ⟨i,hi,old.1,old.2.1,old.2.2,v,⟨code,len,⟨fr.small,fr.large,fr.pair⟩,?_,?_,?_⟩,?_,root,succ,lim⟩
  · change ∀ k j, Rd_entry_d k j (v 1) ↔ M.mem j (v 0) ∧ Rd_entry_d k j T
    rw [e₁]
    exact order
  · change ∀ j a, Rd_entry_d j a (v 2) ↔ M.mem j (v 0) ∧ Rd_entry_d j a Q
    rw [e₂]
    exact mdl
  · change ∀ k j f, It_map_d (v 3) k j f ↔ M.mem j (v 0) ∧ It_map_d G k j f
    rw [e₃]
    exact maps
  · intro j s js u us
    obtain_dep ⟨p,pp,hp⟩ := js
    exact keep j s u ⟨p,pp,inc p hp⟩ us

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryRecursionRead

section _merged_1_RelationHistoryAssemble
/-! # 从全长递归图组装实际迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对六张实际表取并。小行逐字等于原图；大行的每个后继与极限见证都属于同一份并图。 -/
theorem il_lift_assemble_l {ω γ T Q G V z κ J c m D H : M.Domain}
    (fixed : It_diagram_d I ω γ T Q G) (zγ : M.mem z γ)
    (h : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H γ) :
    ∃ Q' G' A F, Il_lifted_d Z ω z κ J V c m D (fun j : Fin 8 => [γ,T,Q,G,Q',G',A,F].get j) := by
  obtain_dep ⟨T₀,Q₀,G₀,small,seq,ord,mdl,map⟩ := il_lift_prefix_l Z fixed (fun _ h => h) h
  have eT := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 small.order.relation fixed.order.relation
    (fun i j => (ord i j).trans ⟨And.right,fun h => ⟨(fixed.order.bound i j h).2,h⟩⟩)
  subst T₀
  obtain_dep ⟨C,range,frames,input⟩ := seq.frames_l Z small
  obtain_dep ⟨U,p,q,pair,_,keep⟩ := il_frames_union_l Z fixed.order frames
  have rows i x (hi : M.mem i γ) : Rd_entry_d i x (U 0) ↔ Rd_entry_d i x Q := by
    obtain_dep ⟨r,v,hr,rv,iv⟩ := frames.cofinal i hi
    exact (((keep r v hr rv).2.1 i x iv).1.trans
      ((((input r v hr rv).1 i x).trans (and_iff_right iv)).trans ((mdl i x).trans (and_iff_right hi))))
  have eQ := p.model_function.1.eq_of_pairMember_iff Z.1 fixed.model_function.1
    (fun i x => ⟨fun h => (rows i x ((p.model_domain i).mpr ⟨x,h⟩)).mp h,
      fun h => (rows i x ((fixed.model_domain i).mpr ⟨x,h⟩)).mpr h⟩)
  have maps i j f (hj : M.mem j γ) : It_map_d (U 1) i j f ↔ It_map_d G i j f := by
    obtain_dep ⟨r,v,hr,rv,jv⟩ := frames.cofinal j hj
    exact (((keep r v hr rv).2.2 i j f jv).1.trans
      ((((input r v hr rv).2 i j f).trans (and_iff_right jv)).trans ((map i j f).trans (and_iff_right hj))))
  have eG := p.map_function.1.eq_of_pairMember_iff Z.1 fixed.map_function.1 (fun a f => by
    constructor
    · intro af
      have ha := (p.map_domain a).mpr ⟨f,af⟩
      obtain_dep ⟨i,j,ij⟩ := fixed.order.relation a ha
      obtain_dep ⟨b,ib,bf⟩ := (maps i j f (fixed.order.bound i j ⟨a,ij,ha⟩).2).mp ⟨a,ij,af⟩
      exact kpair_unique_l M Z.1 ib ij ▸ bf
    · intro af
      have ha := (fixed.map_domain a).mpr ⟨f,af⟩
      obtain_dep ⟨i,j,ij⟩ := fixed.order.relation a ha
      obtain_dep ⟨b,ib,bf⟩ := (maps i j f (fixed.order.bound i j ⟨a,ij,ha⟩).2).mpr ⟨a,ij,af⟩
      exact kpair_unique_l M Z.1 ib ij ▸ bf)
  have paired : Il_pair_rows_d I γ Q G (U 2) (U 3) (U 4) (U 5) := eQ ▸ eG ▸ pair
  refine_pack ⟨U 2,U 3,U 4,U 5,q,paired,?_,?_,?_⟩
  · obtain_dep ⟨r,zr⟩ := (h.1.2.2 z).mp zγ
    obtain_dep ⟨_,_,v,row,_,root,_,_⟩ := il_lift_read_l Z h zr
    obtain_dep ⟨a,b,f,zf,id⟩ := root rfl
    have hrow := (keep r v ((range r).mpr ⟨z,zr⟩) row.1).2.1
    have zv := row.2.1.predecessor_mem
    exact ⟨(hrow z c zv).2.1.mpr a,(hrow z m zv).2.2.1.mpr b,f,(hrow z f zv).2.2.2.mpr zf,id⟩
  · intro i k hi hk
    obtain_dep ⟨r,ir⟩ := (h.1.2.2 i).mp hi
    obtain_dep ⟨_,_,v,row,_,_,succ,_⟩ := il_lift_read_l Z h ir
    obtain_dep ⟨F,n,X,W,j,ζ,J',f,L,b,Y,S,l,iF,kn,nX,zj,kζ,jJ,kf,trace,ib,kl,archive⟩ := succ k hk
    obtain_dep ⟨_,a,leg⟩ := keep r v ((range r).mpr ⟨i,ir⟩) row.1
    have iv := row.2.1.predecessor_mem
    have kv := (row.2.1 k).mpr (.inl hk.predecessor_mem)
    exact_pack ⟨F,n,X,W,j,ζ,J',f,L,b,Y,S,l,iF,(a k n kv).2.1.mpr kn,nX,(leg z k j kv).2.mpr zj,
      kζ,jJ,(a k f kv).2.2.2.mpr kf,trace,(a i b iv).2.1.mpr ib,(leg k i l iv).2.mpr kl,archive⟩
  · intro i d Y W hi hl di my y hy
    obtain_dep ⟨r,ir⟩ := (h.1.2.2 i).mp hi
    obtain_dep ⟨_,_,v,row,_,_,_,lim⟩ := il_lift_read_l Z h ir
    obtain_dep ⟨b,X,S,ib,mx,cover⟩ := lim hl
    obtain_dep ⟨_,a,f⟩ := keep r v ((range r).mpr ⟨i,ir⟩) row.1
    have iv := row.2.1.predecessor_mem
    have e := q.model_function.2 i b d ((a i b iv).2.1.mpr ib) di
    subst d
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx my
    obtain_dep ⟨k,hk,g,x,kg,xy⟩ := cover y hy
    exact_pack ⟨k,hk,g,x,(f k i g iv).2.mpr kg,xy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryAssemble

section _merged_2_RelationHistoryRecursion
/-! # 固定原迭代的任意序数长度提升 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 在同一个对象背景中选择所有阶段。后继使用输入的原滤子，极限使用输入的原腿。
    每个选出的实际记录保留两行和数学证书，全长递归同时保留各阶段的全部交换方程。 -/
theorem il_history_lift_l
    {ω γ T Q G V z d D S c N R m κ J P : M.Domain}
    (hw : M.IsOmega ω) (fixed : It_diagram_d I ω γ T Q G)
    (linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (zd : Rd_entry_d z d Q)
    (successors : Il_input_successors_d Z ω γ Q G z κ J V)
    (limits : Il_input_limits_d Z γ Q G)
    (sub : Ssub_d I c d N R D S) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (thD : Sc_theory_d I ω D S) (thN : Sc_theory_d I ω N R)
    (uD : Sc_uniform_d I ω D S κ) (uN : Sc_uniform_d I ω N R κ)
    (bd : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨m,hm⟩ ⟨P,pN⟩)
    (id : Id_ideal_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨J,sub.subset J jD⟩) :
    ∃ H Q' G' A F, M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H γ ∧
      Il_lifted_d Z ω z κ J V c m D (fun j : Fin 8 => [γ,T,Q,G,Q',G',A,F].get j) := by
  let op := Il_lift_next_d Z ω γ T Q G V z κ J c m D
  let ρ : Env M 12 := ⟨fun j => [ω,γ,T,Q,G,V,z,κ,J,c,m,D].get j,fun _ => z⟩
  let φ : BinarySchema 12 := {
    code := closedₛ il_lift_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest }
  have syntax_eq : φ.denote ρ = op := by
    funext H r
    apply propext
    exact readₛ il_lift_next_sat_l Z (ZF.modelsKP Z) ((ρ.push H).push r) ..
  have zγ := (fixed.model_domain z).mpr ⟨d,zd⟩
  have kN := sub.subset κ kD
  have jN := sub.subset J jD
  have step i H (hi : M.mem i γ) (seq : M.IsRecursiveSequence I op H i) : ∃ r, op H r := by
    have oi := seq.1.1
    rcases oi.classify Z.1 with empty | ⟨ξ,oξ,hs⟩ | lim
    · have e := Z.1.eq_of_same_members i z fun x => iff_of_false (empty x) (hz x)
      subst i
      obtain_dep ⟨H',r,v,code,len,zr,pre,_,nc,mc,f,zf,identity⟩ :=
        il_input_root_l Z hw fixed hz zγ zd sub hm cut
      have inc : M.MemberSubset H H' := by
        intro p hp
        obtain_dep ⟨x,y,xy⟩ := seq.1.2.1.1 p hp
        exact (hz x ((seq.1.2.2 x).mpr ⟨y,p,xy,hp⟩)).elim
      exact ⟨r,il_lift_write_l Z hi seq.1 pre len code zr inc (fun _ => ⟨nc,mc,f,zf,identity⟩)
        (fun k h => (hz k h.predecessor_mem).elim) (fun h => h.2.1.elim (fun x hx => (hz x hx).elim))⟩
    · have pre := il_lift_prefix_l Z fixed (fixed.order.ordinal.transitive i hi) seq
      have zi := oi.empty_mem_of_nonempty (ZF.modelsKP Z) ⟨ξ,hs.predecessor_mem⟩ hz
      obtain_dep ⟨s,zs⟩ := (seq.1.2.2 z).mp zi
      obtain_dep ⟨_,_,u,⟨code,len,_,_,models,_⟩,_,root,_,_⟩ := il_lift_read_l Z seq zs
      obtain_dep ⟨zc,zm,f,zf,identity⟩ := root rfl
      have zsmall := (models z d).mpr ⟨len.predecessor_mem,zd⟩
      have kf := (identity κ κ).mpr ⟨kD,rfl⟩
      have jf := (identity J J).mpr ⟨jD,rfl⟩
      obtain_dep ⟨H',r,v,code',len',pre',entries,F,a,j,n,X,W,q,ζ,J',f',L,b,C,U,l,
        iF,ia,j₀,xn,mx,zq,kq,jq,xf,trace,ib,xl,archive⟩ :=
        il_history_lift_successor_l Z hw hs hi fixed linear successors pre zs code zsmall zc zm zf
          sub.target sub.source kf jf kN hm pN jN kpD kpN thD thN uD uN bd id
      have inc := il_table_subset_l Z seq.1.2.1.1 (fun i a h => (entries i a).mpr (.inl h))
      have new i' (h : M.SuccessorOf i i') : i' = ξ := by
        rcases (hs i').mp h.predecessor_mem with lt | e
        · rcases (h ξ).mp hs.predecessor_mem with gt | e
          · exact (oi.wellOrder.linear.irrefl ξ hs.predecessor_mem
              (oi.wellOrder.linear.trans ξ hs.predecessor_mem i' h.predecessor_mem ξ hs.predecessor_mem gt lt)).elim
          · exact (Z.1.eq_of_same_members ξ i' e).symm
        · exact Z.1.eq_of_same_members i' ξ e
      refine ⟨r,il_lift_write_l Z hi seq.1 pre' len' code' ((entries i r).mpr (.inr ⟨rfl,rfl⟩)) inc
        (fun e => (hz ξ (e ▸ hs.predecessor_mem)).elim) ?_ (fun h => (it_successor_not_limit_l Z.1 oξ hs h).elim)⟩
      intro k hk
      have e := new k hk
      subst k
      exact_pack ⟨F,n,X,W,q,ζ,J',f',L,b,C,U,l,iF,xn,mx,zq,kq,jq,xf,trace,ib,xl,archive⟩
    · have pre := il_lift_prefix_l Z fixed (fixed.order.ordinal.transitive i hi) seq
      obtain_dep ⟨H',r,v,code,len,pre',entries,d',Y,W,row,model,cover⟩ :=
        il_input_append_limit_l Z hw fixed linear limits hi lim pre
      have inc := il_table_subset_l Z seq.1.2.1.1 (fun i a h => (entries i a).mpr (.inl h))
      exact ⟨r,il_lift_write_l Z hi seq.1 pre' len code ((entries i r).mpr (.inr ⟨rfl,rfl⟩)) inc
        (fun e => lim.2.1.elim fun x hx => (hz x (e ▸ hx)).elim)
        (fun k h => (it_successor_not_limit_l Z.1 (oi.mem h.predecessor_mem) h lim).elim)
        (fun _ => ⟨d',Y,W,row,model,fun y hy => by
          obtain_dep ⟨k,g,x,hk,kg,xy⟩ := cover y hy
          exact ⟨k,hk,g,x,kg,xy⟩⟩)⟩
  obtain_dep ⟨H,h⟩ := ZFC.transfinite_dependent_choice_l I CM hw fixed.order.ordinal φ ρ
    (fun i s hi hs => by
      rw [syntax_eq] at hs ⊢
      exact step i s hi hs)
  rw [syntax_eq] at h
  obtain_dep ⟨Q',G',A,F,cert⟩ := il_lift_assemble_l Z fixed zγ h
  exact_pack ⟨H,Q',G',A,F,h,cert⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_RelationHistoryRecursion
