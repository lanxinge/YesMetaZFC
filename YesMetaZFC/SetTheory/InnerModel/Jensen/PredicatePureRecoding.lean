import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureMissing
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQueryTranslation

/-! # 直接沿序数单射变换整张理论

每个原条目都翻译成同级的低条目。对正次数，原条目和译文共享同一个
低阶理论见证，故一次翻译同时适用于所有候选见证。只在早期层中核验语法。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable {z' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

/-- 一个包含全部自然数和 a 以下序数的基本运算闭集，已包含全部合法条目。 -/
theoremₛ Rth_table_d.bounded_l (cl : Rd_closed_d B)
    (wb : M.MemberSubset ω B) (ab : M.MemberSubset a B)
    (h : Rth_table_d k ω c X θ n a p t) : M.MemberSubset t B := by
  have one {u z} (row : Ra_mc_row_d k ω c X a u z) : M.mem z B := by
    obtain_dep ⟨x,v,j,s,xv,js,xa,⟨m,mw,fn⟩,b,i,_,_,_,_,iw,idx,num,_⟩ := row
    have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    have xb := ab x xa
    have jb := wb j jw
    have sb := rd_finite_seq_mem_l Z hw cl xb mw (fn.mono_target_l I ab)
    have vb := cl .opair j s j jb sb jb v (rd_opair_value_l Z.1 js)
    exact cl .opair x v x xb vb xb z (rd_opair_value_l Z.1 xv)
  intro z zt
  rcases h with ⟨_,base⟩ | ⟨_,_,_,_,_,_,next⟩
  · exact one ((base z).mp zt)
  · obtain_dep ⟨_,_,_,_,_,_,_,_,_,row⟩ := (next z).mp zt
    exact one row

variable (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
  (h : Rth_level_d k ω c X θ n D ρ) (tab : Rth_table_d k ω c X θ n α p t)
include ot tx h tab

/-- 只替换默认参数的第一分量，保留证人 b,q,Q。 -/
private theoremₛ rth_transport_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (px : M.mem p X) (yx : M.mem y X) (key : Rd_triple_d y p f e) (low : Rth_at_d D κ y T) :
    ∃ o : Bool, ∀ z z', (∀ u v, M.mem u X → M.mem v X → Sbc_param_d o u v f e →
      (Ra_mc_row_d k ω c X α u z ↔ Ra_mc_row_d k ω c X κ v z')) → (M.mem z t ↔ M.mem z' T) := by
  rcases tab with ⟨empty,base⟩ | ⟨m,_,G,σ,mn,prev,src⟩
  · have dst := ((h.zero_l empty).read_l.mp low).2.2.2
    exact ⟨false,fun z z' read => (base z).trans
      ((read p y px yx ⟨p,y,key,rfl,rfl⟩).trans (dst z').symm)⟩
  obtain_dep ⟨_,_,g,next⟩ := h.prev_l hw mn
  obtain ⟨rfl,rfl⟩ := g.unique_l Z hw ot prev
  have dst := (next.read_l.mp low).2.2.2
  refine ⟨true,fun z z' read => (src z).trans (Iff.trans ?_ (dst z').symm)⟩
  refine exists_congr fun b => and_congr_right fun bs =>
    exists_congr fun q => and_congr_right fun qx =>
    exists_congr fun Q => and_congr_right fun Qx => and_congr_right fun _ => ?_
  have bx := tx b (prev.unfold_l.2.1.sub_l ot _ bs)
  constructor
  · rintro ⟨u,tag,yes⟩
    have ux := tag.closed_l k cl px bx qx Qx
    obtain_dep ⟨r,qr,w,bw,pu⟩ := tag
    obtain_dep ⟨v,vx,yv⟩ := cl.pair_l k yx (pu.mem_l M tr ux).2
    exact ⟨v,⟨r,qr,w,bw,yv⟩,(read u v ux vx ⟨p,y,key,w,yv,pu⟩).mp yes⟩
  · rintro ⟨v,tag,yes⟩
    have vx := tag.closed_l k cl yx bx qx Qx
    obtain_dep ⟨r,qr,w,bw,yv⟩ := tag
    obtain_dep ⟨u,ux,pu⟩ := cl.pair_l k px (yv.mem_l M tr vx).2
    exact ⟨u,⟨r,qr,w,bw,pu⟩,(read u v ux vx ⟨p,y,key,w,yv,pu⟩).mpr yes⟩

theoremₛ Rth_table_d.recoded_l (on' : M.IsOrdinal ν) (lx : Ja_value_d A ν X)
    (hs : Spred_d I c X B R)
    (ol : M.IsOrdinal η) (lu : Ja_value_d V η U) (uX : M.mem U X)
    (wx : M.mem ω X) (wu : M.MemberSubset ω U)
    (aU : M.mem α U) (kU : M.mem κ U)
    (ab : M.SuccessorOf β α) (fx : M.mem f X)
    (fn : M.IsSetInjectionFromTo I f β κ) (px : M.mem p X) (full : Rth_full_d X D κ) :
    M.mem t X := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K on' lx).1
  have tu := ja_value_trans_l K lu
  have cu := (ja_value_closed_l K ol lu).1
  have au := tu α aU
  have ku := tu κ kU
  have sub := tr U uX
  have ax : M.MemberSubset α X := fun x xa => sub x (au x xa)
  have kx : M.MemberSubset κ X := fun x xk => sub x (ku x xk)
  obtain_dep ⟨e,ek,mark⟩ := fn.1.2.2 α ab.predecessor_mem
  obtain_dep ⟨y,key⟩ := pc_triple_exists_l k p f e
  have yx := cl .triple p f e px fx (kx _ ek) y (rd_triple_value_l Z.1 key)
  obtain_dep ⟨T,tX,low⟩ := full y yx
  obtain_dep ⟨o,transport⟩ := rth_transport_l Z hw ot tx h tab tr cl px yx key low
  obtain_dep ⟨φ,spec⟩ := sbc_reader_l Z tr hs o
  obtain_dep ⟨C,cx,sheet⟩ := ja_src_table_l Z on' lx uX tu cu φ
  have read z z' (move : Sbc_move_d k U ω C α κ f e z z') : M.mem z t ↔ M.mem z' T :=
    transport z z' fun _ _ ux vx param =>
      move.read_l Z hw wu sheet fn mark tu tr hs spec ax kx ux vx param
  have hit z (zt : M.mem z t) : ∃ z', M.mem z' T ∧ Sbc_move_d k U ω C α κ f e z z' := by
    have leaf : ∃ u, Ra_mc_row_d k ω c X α u z := by
      rcases tab with ⟨_,base⟩ | ⟨_,_,_,_,_,_,next⟩
      · exact ⟨p,(base z).mp zt⟩
      · obtain_dep ⟨_,_,_,_,_,_,_,u,_,yes⟩ := (next z).mp zt
        exact ⟨u,yes⟩
    obtain_dep ⟨_,row⟩ := leaf
    obtain_dep ⟨z',_,move⟩ := sbc_move_l Z hw wu sheet fn mark ol lu au ku ab row
    exact ⟨z',(read z z' move).mp zt,move⟩
  let ψ : Delta0UnarySchema 8 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (sbc_move_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
        (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (sbc_move_delta_l ..) }
  let σ : Env M 8 := ⟨fun i => [T,U,ω,C,α,κ,f,e].get i,fun _ => X⟩
  have sat z : ψ.toUnarySchema.denote σ z ↔
      ∃ z', M.mem z' T ∧ Sbc_move_d k U ω C α κ f e z z' := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,sbc_move_sat_l k]
    rfl
  obtain_dep ⟨W,wx',cut⟩ := ja_separation_l Z on' lx uX ψ σ (Fin.cases tX
    (Fin.cases uX (Fin.cases wx (Fin.cases cx (Fin.cases (sub α aU)
      (Fin.cases (sub κ kU) (Fin.cases fx (Fin.cases (kx _ ek) (fun j => j.elim0)))))))))
  have eq : t = W := by
    refine Z.1.eq_of_same_members t W fun z => (Iff.trans ?_ (cut z).symm)
    refine ⟨fun zt => ⟨tab.bounded_l Z hw cu wu au z zt,(sat z).mpr (hit z zt)⟩,?_⟩
    rintro ⟨_,yes⟩
    obtain_dep ⟨z',zt,move⟩ := (sat z).mp yes
    exact (read z z' move).mpr zt
  exact eq.symm ▸ wx'

end YesMetaZFC.SetTheory.InnerModel
