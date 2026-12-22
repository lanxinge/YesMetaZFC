import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRowApproximation

/-! # 由缺失子集首次出现的阶段取短 club

令 W 是按阶段递增的 κ 子集之并，各有界阶段的整张表属于旧层。
先在 κ 上取最短的缺失截面。这样每个更短输入区间的最终成功集合已在旧层，
可以剔除永不成功的输入，留下首次成功以前的真初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

open Ideal
variable {δ S z : M.Domain}

/-- 若 W 的一个初段缺失，则长度最小的这种初段必在极限处。 -/
theoremₛ ra_missing_cut_l (l : M.Models KP) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (ok : M.IsOrdinal κ) (kx : M.mem κ X) (wk : M.MemberSubset W κ) (out : ¬ M.mem W X) :
    ∃ δ, M.IsLimitOrdinal δ ∧ M.MemberSubset δ κ ∧ M.mem δ X ∧
      ¬ (∃ D, M.mem D X ∧ Ra_cut_d W δ D) ∧ ∀ i, M.mem i δ → ∃ D, M.mem D X ∧ Ra_cut_d W i D := by
  obtain_dep ⟨b,_,add⟩ := KP.ordinal_successor_l l ok
  obtainₛ B,read := ⟪i ∈ b | ¬ ∃ D ∈ X, Ra_cut_d(W,i,D)⟫
  have kb : M.mem κ B := by
    refine (read κ).mpr ⟨add.predecessor_mem,?_⟩
    rintro ⟨D,dx,cut⟩
    have eq := l.1.eq_of_same_members D W fun x => (ra_cut_iff_l.mp cut x).trans (and_iff_right_of_imp (wk x))
    exact out (eq ▸ dx)
  obtain_dep ⟨δ,db,min⟩ := KP.mem_minimal_exists_d l ⟨κ,kb⟩
  obtain ⟨hi,bad⟩ := (read δ).mp db
  have both : M.MemberSubset δ κ ∧ M.mem δ X ∧ M.IsOrdinal δ := by
    rcases (add _).mp hi with lt | eq
    · exact ⟨ok.transitive _ lt,tr κ kx δ lt,ok.mem lt⟩
    · obtain rfl := l.1.eq_of_same_members δ κ eq
      exact ⟨fun _ h => h,kx,ok⟩
  obtain ⟨sub,dx,od⟩ := both
  have old i (id' : M.mem i δ) : ∃ D, M.mem D X ∧ Ra_cut_d W i D :=
    Classical.byContradiction fun no => min i ((read i).mpr ⟨(add i).mpr (.inl (sub _ id')),no⟩) id'
  refine ⟨δ,?_,sub,dx,bad,old⟩
  rcases od.classify l.1 with empty | ⟨i,_,s⟩ | lim
  · exact (bad ⟨δ,dx,ra_cut_iff_l.mpr fun x => ⟨fun h => (empty x h).elim,And.left⟩⟩).elim
  · exfalso
    obtain_dep ⟨D,dX,cut⟩ := old i s.predecessor_mem
    apply bad
    have part x := ra_cut_iff_l.mp cut x
    by_cases iw : M.mem i W
    · obtain_dep ⟨E,ex,ins⟩ := rd_insert_closed_l l cl dX (tr δ dx i s.predecessor_mem)
      refine ⟨E,ex,ra_cut_iff_l.mpr fun x => (ins x).trans ?_⟩
      rw [part x,s x]
      constructor
      · rintro (⟨xi,xw⟩ | rfl)
        · exact ⟨.inl xi,xw⟩
        · exact ⟨.inr (fun _ => Iff.rfl),iw⟩
      · exact fun h => h.1.imp (fun xi => ⟨xi,h.2⟩) (l.1.eq_of_same_members _ _)
    · refine ⟨D,dX,ra_cut_iff_l.mpr fun x => (part x).trans ?_⟩
      rw [s x]
      exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h =>
        ⟨h.1.resolve_right (fun e => iw (l.1.eq_of_same_members _ _ e ▸ h.2)),h.2⟩⟩
  · exact lim

/-- 每个输入最终成功的集合为 W。P 的第二个坐标是阶段，允许同一输入重复成功。 -/
theoremₛ ja_missing_rows_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ht : Ra_height_d θ X) (lim : M.IsLimitOrdinal θ) (kt : M.mem κ θ)
    (wk : M.MemberSubset W κ) (out : ¬ M.mem W X)
    (all : ∀ i, M.mem i κ → (M.mem i W ↔ ∃ z, M.mem z θ ∧ Rd_entry_d i z P))
    (mono : ∀ i y z, M.mem i κ → M.mem z θ → M.mem y z → Rd_entry_d i y P → Rd_entry_d i z P)
    (history : ∀ a, M.mem a θ → ∃ R, M.mem R X ∧
      ∀ i z, M.mem i κ → M.mem z a → (Rd_entry_d i z R ↔ Rd_entry_d i z P)) :
    ∃ C, Ra_approach_d k κ θ X C := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have ok := lim.1.mem kt
  obtain_dep ⟨δ,ld,dk,dx,miss,old⟩ := ra_missing_cut_l k tr cl ok ((ht κ).mp kt).1 wk out
  have dt := KP.ordinal_mem_transitive_of_subset_l k ld.1 ok dk lim.1.transitive kt
  have late z (zt : M.mem z θ) : ∃ i, M.mem i δ ∧ M.mem i W ∧ ¬ Rd_entry_d i z P := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨b,bt,zb⟩ := lim.2.2 z zt
    obtain_dep ⟨R,rx,read⟩ := history b bt
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
      delta0 := deltaₛ rd_entry0_delta_l .. }
    let ρ : Env M 2 := ⟨Fin.cases z (fun _ => R),fun _ => X⟩
    have sat i : φ.toUnarySchema.denote ρ i ↔ Rd_entry_d i z R := readₛ rd_entry0_sat_l Z.1 ..
    obtain_dep ⟨D,dX,cut⟩ := ja_separation_l Z oa lx dx φ ρ (Fin.cases ((ht z).mp zt).1 (fun _ => rx))
    refine miss ⟨D,dX,ra_cut_iff_l.mpr fun i => (cut i).trans (and_congr_right fun id' =>
      ((sat i).trans (read i z (dk _ id') zb)).trans ?_)⟩
    exact ⟨fun iz => (all i (dk _ id')).mpr ⟨z,zt,iz⟩,fun iw =>
      Classical.byContradiction fun notyet => no ⟨i,id',iw,notyet⟩⟩
  obtainₛ R,rel,cell := ⟪i,z ∈ θ | i ∈ δ ∧ i ∈ W ∧ ¬ rd_entry0_sat_l(i,z,P)⟫ using I
  have rows : Oc_rows_d I δ θ R := by
    constructor
    · intro i y z id' zt yz iz
      obtain_dep ⟨it,_,_,iw,no⟩ := (cell i z).mp iz
      exact (cell i y).mpr ⟨it,lim.1.transitive z zt y yz,id',iw,fun iy => no (mono i y z (dk _ id') zt yz iy)⟩
    · intro i id'
      by_cases iw : M.mem i W
      · obtain_dep ⟨z,zt,iz⟩ := (all i (dk _ id')).mp iw
        exact ⟨z,zt,fun h => ((cell i z).mp h).2.2.2.2 iz⟩
      · exact ⟨κ,kt,fun h => iw ((cell i κ).mp h).2.2.2.1⟩
    · intro z zt
      obtain_dep ⟨i,id',iw,no⟩ := late z zt
      exact ⟨i,id',(cell i z).mpr ⟨lim.1.transitive _ dt i id',zt,id',iw,no⟩⟩
  have window i b (id' : M.mem i δ) (bt : M.mem b θ) :
      ∃ Q, M.mem Q X ∧ ∀ r z, M.mem r i → M.mem z b → (Rd_entry_d r z Q ↔ Rd_entry_d r z R) := by
    obtain_dep ⟨D,dX,cut⟩ := old i id'
    obtain_dep ⟨F,fx,read⟩ := history b bt
    obtain_dep ⟨U,ux,prod⟩ := ja_prod_l k cl dX ((ht b).mp bt).1
    obtain_dep ⟨Q,qx,diff⟩ := cl.exists_l k .diff ux fx ux
    refine ⟨Q,qx,fun r z ri zb => ?_⟩
    have rd := ld.1.transitive _ id' r ri
    have zt := lim.1.transitive _ bt z zb
    constructor
    · rintro ⟨p,rz,pq⟩
      obtain ⟨pu,no⟩ := (diff p).mp pq
      obtain_dep ⟨_,inD,_,_,tag⟩ := (prod p).mp pu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M rz tag
      refine (cell r z).mpr ⟨lim.1.transitive _ dt _ rd,zt,rd,((ra_cut_iff_l.mp cut r).mp inD).2,?_⟩
      intro yes
      obtain_dep ⟨w,code,wf⟩ := (read r z (dk _ rd) zb).mpr yes
      exact no (I.unique code rz ▸ wf)
    · intro h
      obtain_dep ⟨_,_,_,rw',no⟩ := (cell r z).mp h
      obtain_dep ⟨p,rz⟩ := I.total r z
      have pu := (prod p).mpr ⟨r,(ra_cut_iff_l.mp cut r).mpr ⟨ri,rw'⟩,z,zb,rz⟩
      exact ⟨p,rz,(diff p).mpr ⟨pu,fun pf => no ((read r z (dk _ rd) zb).mp ⟨p,rz,pf⟩)⟩⟩
  obtain_dep ⟨C,club,⟨τ,f,rank,small⟩,early⟩ :=
    ja_rows_approach_l Z oa lx ht ld lim.1 (lim.1.transitive _ dt) rows window
  exact ⟨C,club,⟨τ,f,rank,fun x h => dk x (small x h)⟩,early⟩

end YesMetaZFC.SetTheory.InnerModel
