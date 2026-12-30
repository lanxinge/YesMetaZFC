import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansionSuccessor

/-! # 把任意内部次数的缺表化为严格的第一投射

如果同一载体上的所有合格扩张都没有严格的第一投射，便可在模型自己的
自然数上归纳，将每一行的真值图加入谓词。于是每行的所有有界理论表
都属于该层。对缺失子集的定义取投射，立即得到矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (l : M.Models KP) in
private set_predicate Rwc_grade_d / rwc_grade_m (ω X N κ W Y B c θ P A n) in M using l,l.1 :=
  ⟪∃ E e S Q, Rwc_model_d(ω,X,N,κ,W,Y,E,e,S) ∧ Rth_plot_d(ω,c,Y,θ,n,Q) ∧
    (∀ v ∈ Y, ∀ w ∈ Y, ra_tag_sat_l[1] (Y,w,v) → (w ∈ E ↔ v ∈ P)) ∧
    (∀ v ∈ Y, ∀ w ∈ Y, ra_tag_sat_l[2] (Y,w,v) → (w ∈ E ↔ v ∈ Q)) ∧
    Rwc_marker_d(Y,A,E) ∧ Rwc_extension_d(ω,X,Y,B,c,E,e)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rwc_model_d.reduce_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A' β Y) (ht : Ra_height_d θ Y)
    (kt : M.mem κ θ) (model : Rwc_model_d k ω X N κ W Y B c R)
    (marker : Rwc_marker_d Y D B) (out : ¬ M.mem W Y) :
    ∃ E e S σ, Rwc_model_d k ω X N κ W Y E e S ∧ Rwc_marker_d Y D E ∧
      Ra_pr1_d k ω e Y σ ∧ M.mem σ θ ∧ Rwc_extension_d k ω X Y B c E e := by
  have ty := ja_value_trans_l K ly
  have ot := (ht.nonempty_limit_l Z lb.1 ly ((ht _).mp kt).1).1
  have sub : M.MemberSubset θ Y := fun x h => ((ht x).mp h).1
  have ky := ty κ (sub κ kt)
  apply Classical.byContradiction
  intro no
  have all {E e S} (h : Rwc_model_d k ω X N κ W Y E e S) (keep : Rwc_marker_d Y D E)
      (ext : Rwc_extension_d k ω X Y B c E e) : Ra_pr1_d k ω e Y θ := by
    haveₛ⟨σ,pr,sy⟩ := ra_pr1_exists_l Z hw h.1 ty
    rcases KP.ordinal_trichotomy_l k pr.1 ot with eq | lt | gt
    · exact eq ▸ pr
    · exact (no ⟨E,e,S,σ,h,keep,pr,lt,ext⟩).elim
    · exact (KP.mem_irrefl_d k θ ((ht θ).mpr ⟨sy _ gt,ot⟩)).elim
  haveₛ⟨i,zero,_⟩ := hw.1.1
  have zero : Num_d 0 i := zero
  haveₛ⟨P,master⟩ := rth_plot_l Z ω c Y θ i
  have insert {E e S n Q} (h : Rwc_model_d k ω X N κ W Y E e S)
      (keep : Rwc_marker_d Y D E) (ext : Rwc_extension_d k ω X Y B c E e)
      (plot : Rth_plot_d k ω c Y θ n Q) (p : Rwc_s1_d h.1 P) (q : Rwc_s1_d h.1 Q) :
      Rwc_grade_d k ω X N κ W Y B c θ P D n := by
    haveₛ⟨F,fy,⟨φ,pr,cf,read⟩,old,one,two,three⟩ := p.columns_l Z h.1 ty q
      (keep.sigma_l Z h.1 ty h.2.1.1 (fun _ h => h) (rwc_self_l Z h.1))
    haveₛ⟨d,T,good,next⟩ := h.expand_l Z hw old oa lx lb ly ht ky (all h keep ext) fy pr cf read
    exact ⟨F,d,T,Q,good,plot,one,two,.inr (.inr three),ext.trans_l next⟩
  have top {n} (grade : Rwc_grade_d k ω X N κ W Y B c θ P D n) {D ρ}
      (lev : Rth_level_d k ω c Y θ n D ρ) : ρ = θ := by
    haveₛ⟨E,e,S,Q,h,plot,_,two,keep,ext⟩ := grade
    have proj := all h keep ext
    exact fillₛ lev.column_top_l via [show Rnm_tagged_d 2 Y Q E from two, h.2.1]
  have grades : ∀ n, M.mem n ω → Rwc_grade_d k ω X N κ W Y B c θ P D n := by
    apply hw.induction (Rwc_grade_d k ω X N κ W Y B c θ P D)
    · obtainₛ L,read := ⟪n ∈ ω | Rwc_grade_d(ω,X,N,κ,W,Y,B,c,θ,P,D,n)⟫
      exact ⟨L,read⟩
    · intro j empty
      obtain rfl := num_unique_l Z.1 zero empty
      haveₛ first := master.master_l via [model.1, lb.1, model.2.1]
      exact insert model marker Rwc_extension_d.refl_l master first first
    · intro n nw ih m add
      haveₛ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot c Y n nw
      have eq := top ih lev
      subst ρ
      haveₛ⟨E,e,S,Q,h,prev,one,two,keep,ext⟩ := ih
      have proj := all h keep ext
      have one : Rnm_tagged_d 1 Y P E := one
      have two : Rnm_tagged_d 2 Y Q E := two
      haveₛ⟨G,next⟩ := rth_plot_l Z ω c Y θ m
      exact insert h keep ext next (one.sigma_l Z h.1 ty h.2.1.1 (fun _ h => h) (rwc_self_l Z h.1))
        (fillₛ master.successor_l via [h.1, h.2.1])
  haveₛ⟨n,D,ρ,drop⟩ := model.2.2.1.project_l Z hw ot ty model.2.1.1 sub model.1 kt out
  have eq := top (grades n drop.1.unfold_l.1) drop.1
  exact KP.mem_irrefl_d k κ (drop.2.1 κ (eq.symm ▸ kt))

end YesMetaZFC.SetTheory.InnerModel
