import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage

/-! # 以列号为输入、以行号为输出的见证包

见证关系原本验证条目 ⟨y,t⟩。将列 t 通过旧图 f 编为 i，把包改写成
⟨⟨i,y⟩,v⟩，便可用最早见证对每一列选一个行号。列本身无须是序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

private set_predicate Rth_flip_d / rth_flip_m (X f H w) in M using (Extensional M) :=
  ⟪∃ i ∈ X, ∃ y ∈ X, ∃ q ∈ X, ∃ v ∈ X, kpair0_sat_l(w,q,v) ∧ kpair0_sat_l(q,i,y) ∧
    ∃ t ∈ X, rd_entry0_sat_l(t,i,f) ∧ ∃ z ∈ X, kpair0_sat_l(z,y,t) ∧ rd_entry0_sat_l(z,v,H)⟫

private theoremₛ rth_flip_delta_l {d} (X f H w : Term d) :
    (rth_flip_m X f H w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj
    (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _
      (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
private theoremₛ rth_flip_local_l (tv : M.TransitiveSet V) (cv : Rd_closed_d V)
    (sub : M.MemberSubset V X) (fv : M.mem f V) (wv : M.mem w V)
    (cap : Ra_cut_d H V G) : Rth_flip_d X f H w ↔ Rth_flip_d V f G w := by
  constructor
  · rintro ⟨i,_,y,_,q,_,v,_,tag,pair,t,_,ti,z,_,code,u,arr,uh⟩
    obtain ⟨qv,vv⟩ := tag.mem_l M tv wv
    obtain ⟨iv,yv⟩ := pair.mem_l M tv qv
    have tt := (rd_entry_transitive_l tv fv ti).1
    have zv := cv .opair y t y yv tt yv z (rd_opair_value_l Z.1 code)
    have uv := cv .opair z v z zv vv zv u (rd_opair_value_l Z.1 arr)
    exact ⟨i,iv,y,yv,q,qv,v,vv,tag,pair,t,tt,ti,z,zv,code,u,arr,(ra_cut_iff_l.mp cap u).mpr ⟨uv,uh⟩⟩
  · rintro ⟨i,iv,y,yv,q,qv,v,vv,tag,pair,t,tt,ti,z,zv,code,u,arr,ug⟩
    exact ⟨i,sub _ iv,y,sub _ yv,q,sub _ qv,v,sub _ vv,tag,pair,t,sub _ tt,ti,z,sub _ zv,
      code,u,arr,((ra_cut_iff_l.mp cap u).mp ug).2⟩

include Z in
theoremₛ Ra_closed_d.columns_l (lb : M.IsLimitOrdinal β) (lx : Ja_value_d A β X)
    (fx : M.mem f X) (cl : Ra_closed_d H X) :
    ∃ P, Ra_closed_d P X ∧ ∀ i y, M.mem i X → M.mem y X →
      ((∃ w, M.mem w X ∧ M.mem w P ∧ Ra_packet_d X w i y) ↔
        ∃ t, M.mem t X ∧ Rd_entry_d t i f ∧ ∃ z, M.mem z X ∧ KPair_d M z y t ∧
          ∃ v, M.mem v X ∧ Rd_entry_d z v H) := by
  obtainₛ P,read := ⟪w ∈ X | Rth_flip_d(X,f,H,w)⟫
  refine ⟨P,⟨cl.1,?_⟩,?_⟩
  · intro D dx W cut
    obtain_dep ⟨u,ux,pair⟩ := cl.1.pair_l k dx fx
    obtain_dep ⟨δ,db,V,lv,uv⟩ := (ja_limit_l K lb lx u).mp ux
    have vx := ja_value_mem_l K db lv lx
    have tv := ja_value_trans_l K lv
    have cv := (ja_value_closed_l K (lb.1.mem db) lv).1
    have tx := ja_value_trans_l K lx
    obtain ⟨dv,fv⟩ := pair.mem_l M tv uv
    obtain_dep ⟨G,cap⟩ := ra_cut_exists_l k H V
    let φ : Delta0UnarySchema 3 := {
      code := closedₛ rth_flip_m (.bound 1) (.bound 2) (.bound 3) .newest
      delta0 := deltaₛ rth_flip_delta_l .. }
    let η : Env M 3 := ⟨Fin.cases V (Fin.cases f (fun _ => G)),fun _ => X⟩
    have sat w : φ.denote η w ↔ Rth_flip_d V f G w := readₛ rth_flip_sat_l Z.1 ..
    obtain_dep ⟨T,tx',sep⟩ := ja_separation_l Z lb.1 lx dx φ η
      (Fin.cases vx (Fin.cases fx (fun _ => cl.2 _ vx _ cap)))
    have eq : W = T := by
      refine Z.1.eq_of_same_members W T fun w => (ra_cut_iff_l.mp cut w).trans (Iff.trans ?_ (sep w).symm)
      refine and_congr_right fun wd => (read w).trans ((and_iff_right (tx D dx w wd)).trans ?_)
      exact (rth_flip_local_l Z tv cv (tx _ vx) fv (tv D dv w wd) cap).trans (sat w).symm
    exact eq.symm ▸ tx'
  · intro i y ix yx
    constructor
    · rintro ⟨w,_,wp,packet⟩
      obtain_dep ⟨_,j,_,x,_,q,qx,v,vx,tag,pair,t,tt,ti,z,zx,code,edge⟩ := (read w).mp wp
      have other : Ra_packet_d X w j x := ⟨q,qx,v,vx,tag,pair⟩
      obtain ⟨rfl,rfl⟩ := packet.unique_l other
      exact ⟨t,tt,ti,z,zx,code,v,vx,edge⟩
    · rintro ⟨t,tt,ti,z,zx,code,v,vx,edge⟩
      obtain_dep ⟨q,qx,pair⟩ := cl.1.pair_l k ix yx
      obtain_dep ⟨w,wx,tag⟩ := cl.1.pair_l k qx vx
      have wp := (read w).mpr ⟨wx,i,ix,y,yx,q,qx,v,vx,tag,pair,t,tt,ti,z,zx,code,edge⟩
      exact ⟨w,wx,wp,q,qx,v,vx,tag,pair⟩

/-- 同时约束旧集合 D 中的全部列。只要求被考察的列在 X 上单值。 -/
theoremₛ Ra_power_cut_d.column_bound_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν)
    (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ β X) (lb : M.IsLimitOrdinal β)
    (cl : Ra_closed_d H X) (proj : ∀ z, M.mem z X → (M.mem z T ↔ ∃ v, M.mem v X ∧ Rd_entry_d z v H))
    (du : M.mem D U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ b, M.mem b ν ∧
      ∀ t, M.mem t D → ∀ y, M.mem y ν → Rd_entry_d y t T →
        (∀ z, M.mem z X → Rd_entry_d z t T → z = y) → M.mem y b := by
  have ux := ja_value_mono_l K cut.above lu cut.level
  have tx := ja_value_trans_l K cut.level
  obtain_dep ⟨μ,mn,mk,_,lm,low⟩ := Ra_local_size_d.cardinal_l Z hw lim.1 lu lim
    (fun i h => ((ht i).mp h).1) kn num
  obtain_dep ⟨V,f,_,tr,dv,fu,inj⟩ := ja_container_l Z hw lim lu ht mn low du
  obtain_dep ⟨P,cp,read⟩ := cl.columns_l Z lb cut.level (ux _ fu)
  rcases (cut.shrink_l mk).witness_bound_l Z hw lm lim lu ht mn low cp with club | ⟨b,bn,bound⟩
  · exact .inl (club.imp fun _ h => h.mono_l mk)
  refine .inr ⟨b,bn,?_⟩
  rintro t td y yn ⟨z,pair,zt⟩ uniq
  obtain_dep ⟨i,im,ti⟩ := inj.1.2.2 t (tr D dv t td)
  have ix := ux _ ((ht i).mp (lim.1.transitive _ mn _ im)).1
  have yx := ux _ ((ht y).mp yn).1
  have tt := ux _ (ja_value_trans_l K lu D du t td)
  have zx := cl.1 .opair y t y yx tt yx z (rd_opair_value_l Z.1 pair)
  refine bound i y im yn ((read i y ix yx).mpr ⟨t,tt,ti,z,zx,pair,(proj z zx).mp zt⟩) ?_
  intro r w wx wp pack
  have rx := (pack.local_l tx wx).2.1
  obtain_dep ⟨t',_,t'i,q,qx,tag,hit⟩ := (read i r ix rx).mp ⟨w,wx,wp,pack⟩
  obtain rfl := inj.2 t t' i ti t'i
  exact uniq _ rx ⟨q,tag,(proj q qx).mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel
