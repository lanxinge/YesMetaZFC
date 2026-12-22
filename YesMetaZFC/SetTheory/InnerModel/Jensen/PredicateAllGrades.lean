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
private set_predicate Rwc_grade_d / rwc_grade_m (ω X N κ W Y c θ P n) in M using l,l.1 :=
  ⟪∃ E e S Q, Rwc_model_d(ω,X,N,κ,W,Y,E,e,S) ∧ Rth_plot_d(ω,c,Y,θ,n,Q) ∧
    (∀ v ∈ Y, ∀ w ∈ Y, ra_tag_sat_l[1] (Y,w,v) → (w ∈ E ↔ v ∈ P)) ∧
    (∀ v ∈ Y, ∀ w ∈ Y, ra_tag_sat_l[2] (Y,w,v) → (w ∈ E ↔ v ∈ Q))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rwc_model_d.reduce_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A' β Y) (ht : Ra_height_d θ Y)
    (kt : M.mem κ θ) (model : Rwc_model_d k ω X N κ W Y B c R) (out : ¬ M.mem W Y) :
    ∃ E e S σ, Rwc_model_d k ω X N κ W Y E e S ∧ Ra_pr1_d k ω e Y σ ∧ M.mem σ θ := by
  have ty := ja_value_trans_l K ly
  have ot := (ht.nonempty_limit_l Z lb.1 ly ((ht _).mp kt).1).1
  have sub : M.MemberSubset θ Y := fun x h => ((ht x).mp h).1
  have ky := ty κ (sub κ kt)
  apply Classical.byContradiction
  intro no
  have all {E e S} (h : Rwc_model_d k ω X N κ W Y E e S) : Ra_pr1_d k ω e Y θ := by
    obtain_dep ⟨σ,pr,sy⟩ := ra_pr1_exists_l Z hw h.1 ty
    rcases KP.ordinal_trichotomy_l k pr.1 ot with eq | lt | gt
    · exact eq ▸ pr
    · exact (no ⟨E,e,S,σ,h,pr,lt⟩).elim
    · exact (KP.mem_irrefl_d k θ ((ht θ).mpr ⟨sy _ gt,ot⟩)).elim
  obtain_dep ⟨i,zero,_⟩ := hw.1.1
  have zero : Num_d 0 i := zero
  obtain_dep ⟨P,master⟩ := rth_plot_l Z ω c Y θ i
  have insert {E e S n Q} (h : Rwc_model_d k ω X N κ W Y E e S)
      (plot : Rth_plot_d k ω c Y θ n Q) (p : Rwc_s1_d h.1 P) (q : Rwc_s1_d h.1 Q) :
      Rwc_grade_d k ω X N κ W Y c θ P n := by
    obtain_dep ⟨F,fy,⟨φ,pr,cf,read⟩,old,one,two⟩ := p.columns_l Z h.1 ty q
    obtain_dep ⟨d,T,good⟩ := h.expand_l Z hw old oa lx lb ly ht ky (all h) fy pr cf read
    exact ⟨F,d,T,Q,good,plot,one,two⟩
  have top {n} (grade : Rwc_grade_d k ω X N κ W Y c θ P n) {D ρ}
      (lev : Rth_level_d k ω c Y θ n D ρ) : ρ = θ := by
    obtain_dep ⟨E,e,S,Q,h,plot,_,two⟩ := grade
    exact lev.column_top_l Z hw ot plot (show Rnm_tagged_d 2 Y Q E from two) lb ly ht h.2.1
  have grades : ∀ n, M.mem n ω → Rwc_grade_d k ω X N κ W Y c θ P n := by
    apply hw.induction (Rwc_grade_d k ω X N κ W Y c θ P)
    · obtainₛ L,read := ⟪n ∈ ω | Rwc_grade_d(ω,X,N,κ,W,Y,c,θ,P,n)⟫
      exact ⟨L,read⟩
    · intro j empty
      obtain rfl := num_unique_l Z.1 zero empty
      have first := master.master_l Z model.1 hw lb.1 ly model.2.1 zero
      exact insert model master first first
    · intro n nw ih m add
      obtain_dep ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot c Y n nw
      have eq := top ih lev
      subst ρ
      obtain_dep ⟨E,e,S,Q,h,prev,one,two⟩ := ih
      have one : Rnm_tagged_d 1 Y P E := one
      have two : Rnm_tagged_d 2 Y Q E := two
      obtain_dep ⟨G,next⟩ := rth_plot_l Z ω c Y θ m
      exact insert h next (one.sigma_l Z h.1 ty h.2.1.1)
        (master.successor_l Z hw ot lb ly ht h.1 h.2.1 zero one lev prev two add next)
  obtain_dep ⟨n,D,ρ,drop⟩ := model.2.2.1.project_l Z hw ot ty model.2.1.1 sub model.1 kt out
  have eq := top (grades n drop.1.unfold_l.1) drop.1
  exact KP.mem_irrefl_d k κ (drop.2.1 κ (eq.symm ▸ kt))

end YesMetaZFC.SetTheory.InnerModel
