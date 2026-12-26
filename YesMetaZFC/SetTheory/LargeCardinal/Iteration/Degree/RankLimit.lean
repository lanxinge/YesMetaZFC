import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyCone

/-! # 整层因子与实际迭代末站 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d f g i x a r A V t h H D : M.Domain}
variable {F u α B Q s T U W G N σ π θ O z v l δ : M.Domain}
variable {A₀ F' G' K' O' R' R₀ U' V' W₀ X' X₀ c' z₀ α₀ δ' π₀ : M.Domain}

/-- 秩段复制在两个实际极限节点上给出的数据。初等图落到根秩段的像，
扩大陪域后保留有界初等性和内基数。每站的实际投影直接决定这张图。 -/
def Ilc_rank_d (l : M.Models KP) (ω z D θ H V F V' F' Y : M.Domain) : Prop :=
  ∃ d S e W Q A α a R σ, Rd_entry_d ω d V ∧ Smem_d (kp_pair_l l) d Y S ∧
    Rd_entry_d ω e V' ∧ Smem_d (kp_pair_l l) e W Q ∧ M.TransitiveSet W ∧
    M.mem A W ∧ Vr_d W α A ∧ M.IsLimitOrdinal α ∧ Smem_d (kp_pair_l l) a A R ∧
    Smap_d (kp_pair_l l) ω d a Y A σ ∧ Ra_delta_map_d l Y W σ ∧ Ra_cards_d Y W σ ∧
    Ilc_commutes_d ω H F F' σ ∧
    (∀ h, M.IsSetFunctionFromTo (kp_pair_l l) h Y W → Ilc_commutes_d ω H F F' h → σ = h) ∧
    (∃ g, It_map_d F' z ω g ∧ Rd_entry_d D A g ∧ Rd_entry_d θ α g) ∧
    ∀ v, M.mem v A ↔ ∃ i g u, It_map_d F' i ω g ∧ Rd_entry_d u v g ∧
      ∃ X₀ A₀ π₀ z₀ W₀ α₀, Ic_at_d H i X₀ A₀ π₀ z₀ W₀ α₀ ∧ M.mem u A₀

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c ω T O G R)
    (hist : Ic_history_d Z ω T O G R K' ω H T O' G')
    (left : It_limit_extension_d Z ω c ω T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' ω T O' G' R' B δ' U' V' F')
include Z src hist left right

/-- 在已经延伸的原树上使用整层因子。不要求工作模型是带谓词的 Jensen 层。 -/
theoremₛ Ic_history_d.limit_factor_l (zero : ∀ x, ¬ M.mem x z)
    (initial : Ic_at_d H z X D π c' X' θ)
    (info : Ic_branch_limit_d Z ω T O G H O' G' z D π θ B) :
    ∃ Y, Ilc_rank_d k ω z D θ H V F V' F' Y := by
  haveₛ⟨wf,d,N,S,_,e,W,Q,_,A,α,a,R₀,σ,mn,tn,one,mw,tw,two,aw,rank,ma,map,root,square,cover,_⟩ := info
  have branch := wf.1
  haveₛ⟨dc,legs⟩ := left.terminal_l Z src.diagram branch one mn tn
  haveₛ⟨ec,legs'⟩ := right.terminal_l Z hist.diagram branch two mw tw

  haveₛ⟨_,_,ze,_,_,_,_,_,_,_,_,mx,_,model,_,_,lim,_⟩ := hist.row_l Z initial
  haveₛ⟨r,_,rw⟩ := src.omega.1.1
  haveₛ⟨s,sb,_⟩ := branch.cofinal _ rw
  have zb := branch.down _ _ (src.diagram.order.root_l Z zero s (branch.subset _ sb)) sb
  haveₛ⟨g,zg⟩ := (two.domain _).mp zb
  haveₛ⟨da,ta,_⟩ := root _ zg
  have emb := two.elementary _ _ _ _ _ zg ze mx.1
  have last := (emb.limit_l Z src.omega model.source.transitive tw mx mw ta).mp lim
  haveₛ⟨delta,cards⟩ := Smap_d.rank_cards_l Z src.omega tn tw mn ma map aw rank last
  have comm : Ilc_commutes_d ω H F F' σ := by
    intro i _ _ _ _ _ _ f h _ _ _ _ row fi hi xy xu uv
    have iw := (hist.domain _).mpr (row.imp fun _ t => t.1)
    exact square _ _ _ _ _ _ _ _ _ _ _ _ row ((legs _ _ iw).mp fi) ((legs' _ _ iw).mp hi) xy xu _ uv
  refine ⟨N,d,S,e,W,Q,A,α,a,R₀,σ,dc,mn,ec,mw,tw,aw,rank,last,ma,map,delta,cards,comm,?_,
    ⟨g,(legs' _ _ (branch.subset _ zb)).mpr zg,da,ta⟩,fun v => (cover v).trans ?_⟩
  · exact fun h fn law => comm.unique_l Z src hist left right branch one mn tn two mw tw map.1.1 fn law
  constructor
  · rintro ⟨i,h,u,hi,uv,old⟩
    have iw := branch.subset i ((two.domain _).mpr ⟨_,hi⟩)
    exact ⟨i,h,u,(legs' _ _ iw).mpr hi,uv,old⟩
  rintro ⟨i,h,u,hi,uv,X₀,A₀,π₀,z₀,W₀,α₀,row,ua⟩
  have iw := (hist.domain _).mpr (row.imp fun _ t => t.1)
  exact ⟨i,h,u,(legs' _ _ iw).mp hi,uv,X₀,A₀,π₀,z₀,W₀,α₀,row,ua⟩

end YesMetaZFC.SetTheory.LargeCardinal
