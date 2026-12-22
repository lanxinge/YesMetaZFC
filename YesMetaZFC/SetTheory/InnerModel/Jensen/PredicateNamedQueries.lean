import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReductDiagrams

/-! # 以唯一名字给出第零行理论的参数

两种问题使用同一对存在式。第一种问题的低输入为 ⟨b,w,z⟩，
读取名字 w 所指参数 q 的 b 理论中的条目 z。第二种问题以
⟨z,⟨b,w,T⟩⟩ 作低输入，读取参数 ⟨p,b,q,T⟩ 的 a 理论。
这里先保留全部可能的解，核对整张表时再排除多值名字。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

-- v 的八个坐标为 z、记录、b、w、T、查询界、查询参数、q。
variable (e : Extensional M) (o : Bool) in
private set_predicate Rnm_link_d / rnm_link_m (x a p v:8) in M using e,o :=
  ⟪if o then
    kpair0_sat_l(x,v[0],v[1]) ∧ rd_triple0_sat_l(v[1],v[2],v[3],v[4]) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[5],a) ∧ Se_quad_d(v[6],p,v[2],v[7],v[4])
  else rd_triple0_sat_l(x,v[5],v[3],v[0]) ∧ Formula.satisfies_extensionalEq_iff_eq(v[6],v[7])⟫

private theoremₛ rnm_link_delta_l {d} (o : Bool) (x a p : Term d) (v : Fin 8 → Term d) :
    (rnm_link_m o x a p v).IsDelta0 := by
  cases o
  · exact .conj (rd_triple0_delta_l ..) (.atom ..)
  · exact .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.conj (.atom ..) (se_quad_delta_l ..)))

def Rnm_job_d (l : M.Models KP) (ω c X B s : M.Domain) (o : Bool) (a p x : M.Domain) : Prop :=
  ∃ v : Fin 8 → M.Domain, (∀ i, M.mem (v i) X) ∧ Rnm_link_d o x a p v ∧
    Rnm_value_d l X B s (v 3) (v 7) ∧ Ra_mc_row_d l ω c X (v 5) (v 6) (v 0)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw oa lx hs cl

private theoremₛ rnm_job_formula_l (o : Bool) :
    ∃ φ : Formula 1 4, Pr_sigma1_d φ ∧ φ.FreeClosed ∧ ∀ η : Env N₀ 4,
      Formula.satisfies η φ ↔ Rnm_job_d k ω c X B (η.bound 1).val o
        (η.bound 2).val (η.bound 3).val (η.bound 0).val := by
  have tr := ja_value_trans_l K lx
  obtain ⟨φ,hφ,cφ,val⟩ := rnm_value_formula_l Z hs tr
  obtain ⟨ψ,hψ,cψ,uniform⟩ := ra_mc_formula_l Z hw
  have row := uniform oa lx hs cl
  let f : Fin 3 → Term 12 := fun i => .bound (([3,7,9] : List (Fin 12)).get i)
  let g : Fin 3 → Term 12 := fun i => .bound (([0,5,6] : List (Fin 12)).get i)
  obtain ⟨δ,hδ,cδ,both⟩ := pr_s1_conj_l (hφ.bind_l f)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed f (fun _ => rfl) φ).mpr cφ) (hψ.bind_l g)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) ψ).mpr cψ)
  let slot (i : Fin 8) : Term 12 := .bound ⟨i.val,by omega⟩
  let link := rnm_link_m o (.bound 8) (.bound 10) (.bound 11) slot
  have dl : link.IsDelta0 := rnm_link_delta_l ..
  have cr : link.FreeClosed := by balance [rnm_link_m_freeClosed,Eq.refl]
  obtain ⟨q,hq,cq,test⟩ := pr_s1_guard_l (.pure dl) (pr_base_closed_l _ cr) hδ cδ
  refine ⟨rt_exists_m 8 q,hq.rt_exists_l (n := 8),(rt_exists_closed_l _).mpr cq,?_⟩
  intro η
  have line (v : Fin 8 → N₀.Domain) :
      Formula.satisfies (rt_push_d η 8 v) q ↔
        Rnm_link_d o (η.bound 0).val (η.bound 2).val (η.bound 3).val (fun i => (v i).val) ∧
        Rnm_value_d k X B (η.bound 1).val (v 3).val (v 7).val ∧
        Ra_mc_row_d k ω c X (v 5).val (v 6).val (v 0).val := by
    let σ := rt_push_d η 8 v
    refine (test σ).trans (and_congr ?_ ((both σ).trans (and_congr ?_ ?_)))
    · have eq j : (slot j).eval σ = v j := rt_push_new_l η v j
      rw [pr_base_sat_l I k hs tr _ _ dl]
      simp only [link,rnm_link_sat_l Z.1 o,pr_eval_l,eq]
      rfl
    · exact (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ σ .newest f).trans (val _)
    · exact (Formula.satisfies_bind_closed_l ⟨ψ,cψ⟩ σ .newest g).trans (row _)
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨_,fun i => (v i).property,(line v).mp h⟩,
    fun ⟨v,vx,h⟩ => ⟨fun i => ⟨v i,vx i⟩,(line _).mpr h⟩⟩

theoremₛ Ra_pr1_d.jobs_l (proj : Ra_pr1_d k ω c X σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d V β Y) (ht : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (sx : M.mem s X) (ax : M.mem a X) (px : M.mem p X) (o : Bool) :
    ∃ H, Ra_closed_d H Y ∧ ∀ x, M.mem x H ↔ M.mem x Y ∧ Rnm_job_d k ω c X B s o a p x := by
  let η : Env N₀ 3 := ⟨fun i => [⟨s,sx⟩,⟨a,ax⟩,⟨p,px⟩].get i,fun _ => ⟨p,px⟩⟩
  obtain ⟨φ,pr,cf,read⟩ := rnm_job_formula_l Z hw oa lx hs cl o
  obtain_dep ⟨u,n,F,r,i,b,v,ha,iw,bw,fn,query⟩ :=
    pr_s1_query_l Z hw hs (ja_value_trans_l K lx) (fun _ h => h) px pr cf η (fun j => (η.bound j).property)
  obtainₛ H,cut := ⟪x ∈ Y | Ssk_wit_d(ω,c,X,p,u,i,v,x)⟫ using I
  have defH : Ra_s1_subset_d I ω c X Y H := ⟨u,n,F,r,b,v,p,i,ha,bw,fn,px,iw,cut⟩
  refine ⟨H,proj.trace_l Z hw oa lx hs cl lb ly ht yx power defH,?_⟩
  intro x
  refine (cut x).trans (and_congr_right fun xy => ?_)
  let z : N₀.Domain := ⟨x,yx _ xy⟩
  exact (query z).trans (read (η.push z))

omit hw oa lx hs cl in
theoremₛ Rnm_name_d.table_l {l : M.Models KP} (tr : M.TransitiveSet X)
    (qx : M.mem q X) (name : Rnm_name_d l X B s w q)
    (xx : M.mem x X) (tag : Rd_triple_d x b w z) :
    Rnm_job_d l ω c X B s false a p x ↔ Ra_mc_row_d l ω c X b q z := by
  constructor
  · rintro ⟨v,vx,⟨code,eq⟩,val,row⟩
    have code : Rd_triple_d x (v 5) (v 3) (v 0) := code
    have eq : v 6 = v 7 := eq
    obtain ⟨e₁,e₂,e₃⟩ := code.unique_l tag
    have same := name.2 _ (vx 7) (e₂ ▸ val)
    exact e₁ ▸ e₃ ▸ eq.trans same ▸ row
  · intro yes
    have ⟨r,pair,code⟩ := tag
    obtain ⟨bx,rx⟩ := code.mem_l M tr xx
    obtain ⟨wx,zx⟩ := pair.mem_l M tr rx
    let v : Fin 8 → {v // M.mem v X} := fun i =>
      [⟨z,zx⟩,⟨x,xx⟩,⟨x,xx⟩,⟨w,wx⟩,⟨x,xx⟩,⟨b,bx⟩,⟨q,qx⟩,⟨q,qx⟩].get i
    exact ⟨_,fun i => (v i).property,⟨tag,rfl⟩,name.1,yes⟩

omit hw oa lx hs cl in
theoremₛ Rnm_name_d.matrix_l {l : M.Models KP} (tr : M.TransitiveSet X) (cx : Rd_closed_d X)
    (ax : M.mem a X) (px : M.mem p X) (qx : M.mem q X) (name : Rnm_name_d l X B s w q)
    (xx : M.mem x X) (pair : KPair_d M x z v) (tag : Rd_triple_d v b w T) :
    Rnm_job_d l ω c X B s true a p x ↔
      ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d l ω c X a u z := by
  constructor
  · rintro ⟨r,rx,⟨code,triple,eq,pack⟩,val,row⟩
    have eq : r 5 = a := eq
    obtain ⟨ez,ev⟩ := kpair_injective_l M code pair
    have h : Rd_triple_d v (r 2) (r 3) (r 4) := ev ▸ triple
    obtain ⟨eb,ew,et⟩ := h.unique_l tag
    have same := name.2 _ (rx 7) (ew ▸ val)
    exact ⟨r 6,eb ▸ et ▸ same ▸ se_quad_l.mp pack,ez ▸ eq ▸ row⟩
  · rintro ⟨u,pack,row⟩
    obtain ⟨zx,vx⟩ := pair.mem_l M tr xx
    have ⟨r,wt,br⟩ := tag
    obtain ⟨bx,rx⟩ := br.mem_l M tr vx
    obtain ⟨wx,tx⟩ := wt.mem_l M tr rx
    have ux := pack.closed_l l cx px bx qx tx
    let f : Fin 8 → {i // M.mem i X} := fun i =>
      [⟨z,zx⟩,⟨v,vx⟩,⟨b,bx⟩,⟨w,wx⟩,⟨T,tx⟩,⟨a,ax⟩,⟨u,ux⟩,⟨q,qx⟩].get i
    exact ⟨_,fun i => (f i).property,⟨pair,tag,rfl,se_quad_l.mpr pack⟩,name.1,row⟩

end YesMetaZFC.SetTheory.InnerModel
