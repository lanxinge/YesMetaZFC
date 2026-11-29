import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionRead

/-! # 从全长递归图组装实际迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对六张实际表取并。小行逐字等于原图；大行的每个后继与极限见证都属于同一份并图。 -/
theorem il_lift_assemble_l {ω γ T Q G V z κ J c m D H : M.Domain}
    (fixed : It_diagram_d I ω γ T Q G) (zγ : M.mem z γ)
    (h : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H γ) :
    ∃ Q' G' A F, Il_lifted_d Z ω z κ J V c m D (fun j : Fin 8 => [γ,T,Q,G,Q',G',A,F].get j) := by
  obtain ⟨T₀,Q₀,G₀,small,seq,ord,mdl,map⟩ := il_lift_prefix_l Z fixed (fun _ h => h) h
  have eT := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 small.order.relation fixed.order.relation
    (fun i j => (ord i j).trans ⟨And.right,fun h => ⟨(fixed.order.bound i j h).2,h⟩⟩)
  subst T₀
  obtain ⟨C,range,frames,input⟩ := seq.frames_l Z small
  obtain ⟨U,p,q,pair,_,keep⟩ := il_frames_union_l Z fixed.order frames
  have rows i x (hi : M.mem i γ) : Rd_entry_d i x (U 0) ↔ Rd_entry_d i x Q := by
    obtain ⟨r,v,hr,rv,iv⟩ := frames.cofinal i hi
    exact (((keep r v hr rv).2.1 i x iv).1.trans
      ((((input r v hr rv).1 i x).trans (and_iff_right iv)).trans ((mdl i x).trans (and_iff_right hi))))
  have eQ := p.model_function.1.eq_of_pairMember_iff Z.1 fixed.model_function.1
    (fun i x => ⟨fun h => (rows i x ((p.model_domain i).mpr ⟨x,h⟩)).mp h,
      fun h => (rows i x ((fixed.model_domain i).mpr ⟨x,h⟩)).mpr h⟩)
  have maps i j f (hj : M.mem j γ) : It_map_d (U 1) i j f ↔ It_map_d G i j f := by
    obtain ⟨r,v,hr,rv,jv⟩ := frames.cofinal j hj
    exact (((keep r v hr rv).2.2 i j f jv).1.trans
      ((((input r v hr rv).2 i j f).trans (and_iff_right jv)).trans ((map i j f).trans (and_iff_right hj))))
  have eG := p.map_function.1.eq_of_pairMember_iff Z.1 fixed.map_function.1 (fun a f => by
    constructor
    · intro af
      have ha := (p.map_domain a).mpr ⟨f,af⟩
      obtain ⟨i,j,ij⟩ := fixed.order.relation a ha
      obtain ⟨b,ib,bf⟩ := (maps i j f (fixed.order.bound i j ⟨a,ij,ha⟩).2).mp ⟨a,ij,af⟩
      exact kpair_unique_l M Z.1 ib ij ▸ bf
    · intro af
      have ha := (fixed.map_domain a).mpr ⟨f,af⟩
      obtain ⟨i,j,ij⟩ := fixed.order.relation a ha
      obtain ⟨b,ib,bf⟩ := (maps i j f (fixed.order.bound i j ⟨a,ij,ha⟩).2).mpr ⟨a,ij,af⟩
      exact kpair_unique_l M Z.1 ib ij ▸ bf)
  have paired : Il_pair_rows_d I γ Q G (U 2) (U 3) (U 4) (U 5) := eQ ▸ eG ▸ pair
  refine ⟨U 2,U 3,U 4,U 5,q,paired,?_,?_,?_⟩
  · obtain ⟨r,zr⟩ := (h.1.2.2 z).mp zγ
    obtain ⟨_,_,v,row,_,root,_,_⟩ := il_lift_read_l Z h zr
    obtain ⟨a,b,f,zf,id⟩ := root rfl
    have hrow := (keep r v ((range r).mpr ⟨z,zr⟩) row.1).2.1
    have zv := row.2.1.predecessor_mem
    exact ⟨(hrow z c zv).2.1.mpr a,(hrow z m zv).2.2.1.mpr b,f,(hrow z f zv).2.2.2.mpr zf,id⟩
  · intro i k hi hk
    obtain ⟨r,ir⟩ := (h.1.2.2 i).mp hi
    obtain ⟨_,_,v,row,_,_,succ,_⟩ := il_lift_read_l Z h ir
    obtain ⟨F,n,X,W,j,ζ,J',f,L,b,Y,S,l,iF,kn,nX,zj,kζ,jJ,kf,trace,ib,kl,archive⟩ := succ k hk
    obtain ⟨_,a,leg⟩ := keep r v ((range r).mpr ⟨i,ir⟩) row.1
    have iv := row.2.1.predecessor_mem
    have kv := (row.2.1 k).mpr (.inl hk.predecessor_mem)
    exact ⟨F,n,X,W,j,ζ,J',f,L,b,Y,S,l,iF,(a k n kv).2.1.mpr kn,nX,(leg z k j kv).2.mpr zj,
      kζ,jJ,(a k f kv).2.2.2.mpr kf,trace,(a i b iv).2.1.mpr ib,(leg k i l iv).2.mpr kl,archive⟩
  · intro i d Y W hi hl di my y hy
    obtain ⟨r,ir⟩ := (h.1.2.2 i).mp hi
    obtain ⟨_,_,v,row,_,_,_,lim⟩ := il_lift_read_l Z h ir
    obtain ⟨b,X,S,ib,mx,cover⟩ := lim hl
    obtain ⟨_,a,f⟩ := keep r v ((range r).mpr ⟨i,ir⟩) row.1
    have iv := row.2.1.predecessor_mem
    have e := q.model_function.2 i b d ((a i b iv).2.1.mpr ib) di
    subst d
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx my
    obtain ⟨k,hk,g,x,kg,xy⟩ := cover y hy
    exact ⟨k,hk,g,x,(f k i g iv).2.mpr kg,xy⟩

end YesMetaZFC.SetTheory.Pmax
