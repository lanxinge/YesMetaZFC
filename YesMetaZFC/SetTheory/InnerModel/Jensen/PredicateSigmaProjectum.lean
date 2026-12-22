import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNameQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull

/-! # 原生 Σ₁ 投射与第零行缺表

从完整 κ 理论读出任意内部程序在 κ 以下的截面。反向用可截取性把整张理论
写成单个存在式，再用旧层的一个传递集给全部条目编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw oa lx hs

private theoremₛ rnm_answer_query_l :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t
      (fun y u => ∃ w p, KPair_d M u w p ∧ Rnm_value_d k X B p w y) := by
  have tr := ja_value_trans_l K lx
  obtain_dep ⟨x,xx⟩ := hs.1.2.1
  obtain ⟨φ,pr,hc,read⟩ := rnm_value_formula_l Z hs tr
  let g : Formula 1 4 := kpair0_m (.bound 3) .newest (.bound 1)
  let arg : Fin 3 → Term 4 := fun j => .bound (([0,2,1] : List (Fin 4)).get j)
  have dg : g.IsDelta0 := kpair0_delta_l ..
  have cg : g.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  obtain ⟨ψ,hψ,cψ,test⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l g cg) (pr.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr hc)
  refine rth_query_l Z hw tr (ja_value_closed_l K oa lx).1 (ja_nat_subset_l Z hw lx xx) hs
    (φ := .existsE (.existsE ψ)) (.existsE (.existsE hψ)) cψ ?_
  intro η
  have row (p w : N₀.Domain) :
      Formula.satisfies ((η.push p).push w) ψ ↔ KPair_d M (η.bound 1).val w.val p.val ∧
        Rnm_value_d k X B p.val w.val (η.bound 0).val := by
    let σ := (η.push p).push w
    exact (test σ).trans (and_congr
      ((pr_base_sat_l I k hs tr σ g dg).trans (kpair0_sat_l Z.1 _ (.bound 3) .newest (.bound 1)))
      ((Formula.satisfies_bind_closed_l ⟨φ,hc⟩ σ .newest arg).trans (read _)))
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨p,w,h⟩
    exact ⟨w.val,p.val,(row p w).mp h⟩
  · rintro ⟨w,p,pair,h⟩
    obtain ⟨wx,px⟩ := pair.mem_l M tr (η.bound 1).property
    exact ⟨⟨p,px⟩,⟨w,wx⟩,(row ..).mpr ⟨pair,h⟩⟩

include cl

/-- 实参列本身不要求由 κ 以下序数组成。 -/
theoremₛ Rth_base_d.separate_l (ok : M.IsOrdinal κ) (kx : M.mem κ X)
    (base : Rth_base_d k ω c X θ D) (full : Rth_full_d X D κ)
    (dx : M.mem d X) (dk : M.MemberSubset d κ)
    (defW : Ra_s1_subset_d I ω c X d W) : M.mem W X := by
  obtain_dep ⟨a,n,F,r,m,s,p,i,ha,mw,fn,px,iw,defW⟩ := defW
  have tr := ja_value_trans_l K lx
  have ax := ja_sformula_mem_l Z hw oa lx px ha.1
  have ix := ja_nat_subset_l Z hw lx px i iw
  have sx := rd_finite_seq_mem_l Z hw cl.1 px mw fn
  obtain_dep ⟨q,code⟩ := pc_triple_exists_l k a i s
  have qx := cl.1 .triple a i s ax ix sx q (rd_triple_value_l Z.1 code)
  obtain_dep ⟨w,wx,tag⟩ := cl.1.tag_l k 1 qx
  obtain_dep ⟨u,uX,pair⟩ := cl.1.pair_l k wx px
  obtain_dep ⟨t,tx,query⟩ := rnm_answer_query_l Z hw oa lx hs
  obtain_dep ⟨Q,qX,row⟩ := full u uX
  obtain_dep ⟨E,ex,img⟩ := cl.1.exists_l k .fiber qX tx qX
  apply (cl.1.with_pred_l k ex).2 d dx W
  refine ra_cut_iff_l.mpr fun y => (defW y).trans (and_congr_right fun yd => ?_)
  have answer := (img y).trans ((query.base_l base row ok (tr κ kx) (x := y)).trans (and_iff_right (dk _ yd)))
  rw [answer]
  rw [← Rnm_value_d.program_l Z hw oa lx hs cl px (tr _ dx _ yd) ha iw sx tag code qx]
  refine ⟨fun h => ⟨w,p,pair,h⟩,?_⟩
  rintro ⟨_,_,code,yes⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
  exact yes

/-- 有一个可在投射以下编号的域包住全部条目时，实际的完整表属于原层。 -/
theoremₛ Ra_pr1_d.table_mem_l (proj : Ra_pr1_d k ω c X ρ)
    (kr : M.mem κ ρ) (low : M.MemberSubset κ X) (fx : M.mem f X)
    (inj : M.IsSetInjectionFromTo I f T κ) (tx : M.mem T X)
    (dx : M.mem d X) (px : M.mem p X)
    (tab : Ra_mc_d k ω c X d p Q) (qt : M.MemberSubset Q T) : M.mem Q X := by
  have tr := ja_value_trans_l K lx
  obtain ⟨φ,pr,hc,uniform⟩ := ra_mc_formula_l Z hw
  have read := uniform oa lx hs cl
  let η : Env N₀ 2 := ⟨Fin.cases ⟨d,dx⟩ (fun _ => ⟨p,px⟩),fun _ => ⟨p,px⟩⟩
  obtain_dep ⟨a,n,F,r,i,b,s,ha,iw,bw,fn,test⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) px pr hc η (fun j => (η.bound j).property)
  have defQ : Ra_s1_subset_d I ω c X T Q := by
    refine ⟨a,n,F,r,b,s,p,i,ha,bw,fn,px,iw,?_⟩
    intro z
    rw [← and_iff_right_of_imp (qt z)]
    refine and_congr_right fun zt => ?_
    let x : N₀.Domain := ⟨z,tr T tx z zt⟩
    exact (tab z).trans ((read (η.push x)).symm.trans (test x).symm)
  obtain_dep ⟨E,ex,_,dec⟩ := proj.image_separation_l Z hw oa lx hs cl kr low fx inj defQ
  exact ja_preimage_mem_l Z oa lx fx ex dec

/-- 投射大于 κ 时，每个旧序数上的整表都能同时读回。 -/
theoremₛ Ra_pr1_d.full_l (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d V ν U)
    (ht : Ra_height_d ν U) (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (dn : M.mem d ν) (dt : M.mem d θ) (base : Rth_base_d k ω c X θ D)
    (proj : Ra_pr1_d k ω c X ρ) (kr : M.mem κ ρ) : Rth_full_d X D d := by
  have ku := ((ht κ).mp kn).1
  have kx := ux κ ku
  have tr := ja_value_trans_l K lx
  have du := ((ht d).mp dn).1
  obtain_dep ⟨δ,an,Y,ly,dy⟩ := (ja_limit_l K lim lu d).mp du
  obtain_dep ⟨T,f,tu,tt,yt,fu,inj⟩ := ja_container_l Z hw lim lu ht kn num (ja_value_mem_l K an ly lu)
  intro p px
  obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := d) (p := p) hw
  obtain_dep ⟨e,zero,_⟩ := hw.1.1
  have eTab : Rth_table_d k ω c X θ e d p Q := .inl ⟨zero,tab⟩
  have low := eTab.bounded_l Z hw (ja_value_closed_l K (lim.1.mem an) ly).1
    (ja_nat_subset_l Z hw ly dy) (ja_value_trans_l K ly d dy)
  have qx := proj.table_mem_l Z hw oa lx hs cl kr (tr κ kx) (ux _ fu) inj (ux _ tu) (ux _ du) px tab
    (fun z h => tt _ yt z (low z h))
  exact ⟨Q,qx,base.read_l.mpr ⟨dt,px,qx,tab⟩⟩

variable (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d V ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U) (ux : M.MemberSubset U X)
    (kt : M.mem κ θ) (proj : Ra_pr1_d k ω c X σ)
include lim lu ht kn num ux kt proj

theoremₛ Rth_base_d.projectum_l (base : Rth_base_d k ω c X θ D) :
    Rth_full_d X D κ ↔ M.mem κ σ := by
  refine ⟨fun full => ?_,proj.full_l Z hw oa lx hs cl lim lu ht kn num ux kn kt base⟩
  have ok := lim.1.mem kn
  by_cases high : M.mem κ σ
  · exact high
  have sk : M.MemberSubset σ κ := by
    rcases KP.ordinal_trichotomy_l k proj.1 ok with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact ok.transitive _ lt
    · exact (high gt).elim
  have sn := KP.ordinal_mem_transitive_of_subset_l k proj.1 ok sk lim.1.transitive kn
  obtain_dep ⟨W,out,defW⟩ := proj.2.1
  exact (out (fillₛ base.separate_l via [ux _ ((ht κ).mp kn).1, ux _ ((ht σ).mp sn).1])).elim

/-- 第零行是最先缺失的一行，当且仅当原生 Σ₁ 投射不超过 κ。 -/
theoremₛ Rth_drop_d.zero_iff_l (ot : M.IsOrdinal θ) (drop : Rth_drop_d k ω c X θ κ n D ρ) :
    Num_d 0 n ↔ M.MemberSubset σ κ := by
  obtain_dep ⟨e,zero,ew⟩ := hw.1.1
  obtain_dep ⟨G,τ,g⟩ := rth_level_exists_l Z hw ot c X e ew
  have iff := (g.zero_l zero).projectum_l Z hw oa lx hs cl lim lu ht kn num ux kt proj
  constructor
  · intro empty
    rcases KP.ordinal_trichotomy_l k proj.1 (lim.1.mem kn) with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (lim.1.mem kn).transitive σ lt
    obtain_dep ⟨rt,p,px,t,tab,out⟩ := drop.missing_l Z hw ot kt
    have rn := KP.ordinal_mem_transitive_of_subset_l k (ot.mem rt) (lim.1.mem kn)
      drop.2.1 lim.1.transitive kn
    have all := proj.full_l Z hw oa lx hs cl lim lu ht kn num ux rn rt (drop.1.zero_l empty) gt
    obtain_dep ⟨Q,qx,row⟩ := all p px
    have same := tab.unique_l Z hw ot (((drop.1.entry_l Z hw ot).mp row).2.2.2)
    exact (out (same.symm ▸ qx)).elim
  · intro low
    show ∀ i, ¬ M.mem i n
    intro i h
    have en := ((hw.isOrdinal k).mem drop.1.unfold_l.1).empty_mem_of_nonempty k ⟨i,h⟩ zero
    exact KP.mem_irrefl_d k κ (low _ (iff.mp (g.unfold_l.2.1.2 κ (drop.2.2 e en G τ g))))

end YesMetaZFC.SetTheory.InnerModel
