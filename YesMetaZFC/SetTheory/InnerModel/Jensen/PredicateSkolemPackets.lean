import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameClosure

/-! # 任意可截取扩张上的单值 Skolem 见证

把输入四元组、返回值与局部真值证书组成一个包。在构造层自己的良序上
选最早的整包，证书中的谓词迹则取自实际解释的谓词，两者可以不同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

variable (l : M.Models KP) in
private set_predicate Rnm_packet_d / rnm_packet_m (X B w) in M using l,l.1 :=
  ⟪∃ q ∈ X, ∃ v ∈ X, kpair0_sat_l(w,q,v) ∧
    ∃ t ∈ X, ∃ x ∈ X, kpair0_sat_l(q,t,x) ∧
    ∃ u ∈ X, ∃ a ∈ X, ∃ i ∈ X, ∃ s ∈ X, Se_quad_d(t,u,a,i,s) ∧
    ∃ U ∈ X, ∃ D ∈ X, ∃ S ∈ X, ∃ W ∈ X, Se_quad_d(v,U,D,S,W) ∧
      Ra_cut_d(B,U,D) ∧ Ra_swc_d(x,U,D,S,W,u,a,i,s)⟫

private theoremₛ rnm_packet_delta_l {d} (X B w : Term d) : (rnm_packet_m X B w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) <|
    .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) <|
      .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (se_quad_delta_l ..) <|
        .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (se_quad_delta_l ..)
          (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..))))))))))))))

private theoremₛ rnm_packet_local_l {l : M.Models KP} (ty : M.TransitiveSet Y)
    (yx : M.MemberSubset Y X) (wy : M.mem w Y) (cap : Ra_cut_d B Y P) :
    Rnm_packet_d l X B w ↔ Rnm_packet_d l Y P w := by
  have same {U D} (uy : M.mem U Y) : Ra_cut_d B U D ↔ Ra_cut_d P U D := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun xu =>
      ((ra_cut_iff_l.mp cap x).trans (and_iff_right (ty U uy x xu))).symm)
  constructor
  · rintro ⟨q,_,v,_,qv,t,_,x,_,tx,u,_,a,_,i,_,s,_,code,U,_,D,_,S,_,W,_,quad,cut,val⟩
    obtain ⟨qy,vy⟩ := qv.mem_l M ty wy
    obtain ⟨ty',xy⟩ := tx.mem_l M ty qy
    obtain ⟨uy,ay,iy,sy⟩ := (se_quad_l.mp code).mem_l ty ty'
    obtain ⟨cy,dy,ry,vy'⟩ := (se_quad_l.mp quad).mem_l ty vy
    exact ⟨q,qy,v,vy,qv,t,ty',x,xy,tx,u,uy,a,ay,i,iy,s,sy,code,U,cy,D,dy,S,ry,W,vy',quad,(same cy).mp cut,val⟩
  · rintro ⟨q,qy,v,vy,qv,t,ty',x,xy,tx,u,uy,a,ay,i,iy,s,sy,code,U,cy,D,dy,S,ry,W,vy',quad,cut,val⟩
    exact ⟨q,yx _ qy,v,yx _ vy,qv,t,yx _ ty',x,yx _ xy,tx,u,yx _ uy,a,yx _ ay,i,yx _ iy,s,yx _ sy,
      code,U,yx _ cy,D,yx _ dy,S,yx _ ry,W,yx _ vy',quad,(same cy).mpr cut,val⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (cl : Ra_closed_d B X)
include Z oa lx cl

private theoremₛ rnm_packets_closed_l :
    ∃ H, Ra_closed_d H X ∧ ∀ w, M.mem w H ↔ M.mem w X ∧ Rnm_packet_d k X B w := by
  obtainₛ H,read := ⟪w ∈ X | Rnm_packet_d(X,B,w)⟫
  have tr := ja_value_trans_l K lx
  refine ⟨H,⟨cl.1,?_⟩,read⟩
  intro D dx Q cut
  obtain_dep ⟨Y,yx,ty,dy⟩ := ja_transitive_enclosure_l Z lx dx
  obtain_dep ⟨P,cap⟩ := ra_cut_exists_l k B Y
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rnm_packet_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ rnm_packet_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases Y (fun _ => P),fun _ => X⟩
  have sat w : φ.denote η w ↔ Rnm_packet_d k Y P w := readₛ rnm_packet_sat_l k ..
  obtain_dep ⟨W,wx,sep⟩ := ja_separation_l Z oa lx dx φ η (Fin.cases yx (fun _ => cl.2 _ yx _ cap))
  have eq : Q = W := by
    refine Z.1.eq_of_same_members Q W fun w => (ra_cut_iff_l.mp cut w).trans (Iff.trans ?_ (sep w).symm)
    refine and_congr_right fun wd => (read w).trans ((and_iff_right (tr D dx w wd)).trans ?_)
    exact (rnm_packet_local_l ty (tr _ yx) (ty _ dy w wd) cap).trans (sat w).symm
  exact eq.symm ▸ wx

/-- G 只在有解时返回一个值。P 存放选中的完整包，保证 G 可以由一次存在量词读出。 -/
structure Rnm_selection_d (l : M.Models KP) (ω c X P G : M.Domain) : Prop where
  subset : M.MemberSubset P X
  closed : Ra_closed_d P X
  witness : Ra_witness_d X P G
  function : M.IsSetFunction (kp_pair_l l) G
  values : ∀ ⦃t u a i s n F r⦄, M.mem t X → Rd_quad_d t u a i s →
    Ss1_formula_d (kp_pair_l l) ω a n F r → M.mem i ω →
    (∀ y, Rd_entry_d t y G → M.mem y X ∧ Ssk_wit_d (kp_pair_l l) ω c X u a i s y) ∧
    ((∃ y, M.mem y X ∧ Ssk_wit_d (kp_pair_l l) ω c X u a i s y) → ∃ y, Rd_entry_d t y G)

theoremₛ rnm_selection_l (hw : M.IsOmega ω) (hs : Spred_d I c X B R) :
    ∃ P G, Rnm_selection_d k ω c X P G := by
  obtain_dep ⟨H,ch,read⟩ := rnm_packets_closed_l Z oa lx cl
  obtain_dep ⟨P,G,sub,cp,proj,fn,take,has⟩ := ch.choose_witness_l Z oa lx
  have tr := ja_value_trans_l K lx
  refine ⟨P,G,sub,cp,proj,fn,?_⟩
  intro t u a i s n F r tx tag ha iw
  obtain ⟨ux,ax,ix,sx⟩ := tag.mem_l tr tx
  constructor
  · intro y ty
    obtain_dep ⟨w,_,wh,pack⟩ := take t y ty
    obtain_dep ⟨_,q,qx,v,vx,pair,t',_,x,xx,code,u',_,a',_,i',_,s',_,quad,
      U,uu,D,dx,S,rx,W,wx,_,cut,ok⟩ := (read w).mp wh
    obtain ⟨rfl,rfl⟩ := pack.unique_l (show Ra_packet_d X w t' x from ⟨q,qx,v,vx,pair,code⟩)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tag.unique_l (se_quad_l.mp quad)
    exact ⟨xx,(ja_s1_witness_cert_l Z hw oa lx hs cl ha ax ux iw xx).mpr
      ⟨⟨U,uu⟩,⟨D,dx⟩,⟨S,rx⟩,⟨W,wx⟩,cut,ok⟩⟩
  · rintro ⟨y,yx,yes⟩
    obtain_dep ⟨U,D,S,W,cut,ok⟩ := (ja_s1_witness_cert_l Z hw oa lx hs cl ha ax ux iw yx).mp yes
    obtain_dep ⟨v,quad⟩ := rd_quad_exists_l k U.val D.val S.val W.val
    have vx := quad.closed_l k cl.1 U.property D.property S.property W.property
    obtain_dep ⟨q,qx,pair⟩ := cl.1.pair_l k tx yx
    obtain_dep ⟨w,wx,pack⟩ := cl.1.pair_l k qx vx
    have wh := (read w).mpr ⟨wx,q,qx,v,vx,pack,t,tx,y,yx,pair,u,ux,a,ax,i,ix,s,sx,se_quad_l.mpr tag,
      _,U.property,_,D.property,_,S.property,_,W.property,se_quad_l.mpr quad,cut,ok⟩
    exact has t y w wx wh ⟨q,qx,v,vx,pack,pair⟩

end YesMetaZFC.SetTheory.InnerModel
