import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProduct
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! # 下降纤维积在实数第一坐标上的实际树投影 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem td_recode_inverse_l {n P Q f g b q : M.Domain}
    (ff : M.IsSetInjectionFromTo I f P Q)
    (inv : ∀ v u, Rd_entry_d v u g ↔ Rd_entry_d u v f)
    (fb : M.IsSetFunctionFromTo I b n P) (fq : M.IsSetFunctionFromTo I q n Q)
    (rec : Fseq_recode_d I f b q) : Fseq_recode_d I g q b := by
  refine ⟨fb.1.1,fun i u => ⟨?_,?_⟩⟩
  · intro iu
    obtain_dep ⟨v,_,iv⟩ := fq.2.2 i (fb.input_mem_of_pairMember iu)
    obtain_dep ⟨u',iu',uv⟩ := (rec.2 i v).mp iv
    exact ⟨v,iv,(inv v u).mpr (fb.1.2 i u' u iu' iu ▸ uv)⟩
  · rintro ⟨v,iv,vu⟩
    obtain_dep ⟨u',iu',uv⟩ := (rec.2 i v).mp iv
    exact ff.2 u' u v uv ((inv v u).mp vu) ▸ iu'

/-- 沿实际字母双射取树的像，在原词域上给出精确回拉方程。 -/
theorem td_fiber_tree_image_l {ω P Q f H J T : M.Domain}
    (space : Fseq_space_d I ω P H) (words : Fseq_space_d I ω Q J) (tree : Tree_d H T)
    (bij : M.IsSetBijectionFromTo I f P Q) :
    ∃ S, Tree_d J S ∧ Tr_pull_d I f H S T := by
  obtain_dep ⟨g,ig,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨S,pull⟩ := tr_pull_exists_l I Z g J T
  refine ⟨S,pull.tree_l I Z ig.1.1 words space tree,fun b => ⟨?_,?_⟩⟩
  · intro bt
    have bh := tree.1 b bt
    obtain_dep ⟨n,nw,fb⟩ := (space b).mp bh
    obtain_dep ⟨q,fq,bq⟩ := ZF.fseq_compose_l I Z bij.1.1 fb
    have qb := td_recode_inverse_l Z bij.1 inv fb fq bq
    exact ⟨bh,q,(pull q).mpr ⟨(words q).mpr ⟨n,nw,fq⟩,b,bt,qb⟩,bq⟩
  · rintro ⟨bh,q,qS,bq⟩
    obtain_dep ⟨n,_,fb⟩ := (space b).mp bh
    have fq := bq.function_l I Z bij.1.1 fb
    have qb := td_recode_inverse_l Z bij.1 inv fb fq bq
    obtain_dep ⟨_,b',bt,qb'⟩ := (pull q).mp qS
    exact qb'.unique_l I Z.1 qb ▸ bt

/-- 字母重括号保留同步词的实数列。 -/
private theorem td_fiber_left_l {ω L V Y Q f b q w a x h k : M.Domain}
    (read : ∀ u v, Rd_entry_d u v f → ∃ i j c l r,
      KPair_d M l i j ∧ KPair_d M u l c ∧ KPair_d M r j c ∧ KPair_d M v i r)
    (fq : M.IsSetFunctionFromTo I q ω Q) (fw : M.IsSetFunctionFromTo I w ω V)
    (aux : M.IsCartesianProduct I Y L ω) (letters : M.IsCartesianProduct I V ω Y)
    (rec : Fseq_recode_d I f b q) (zip : Td_zip_d w a b)
    (cols : Td_sync_columns_d Z ω L w x h k) :
    M.IsLeftFunctionProjection I x q ω ω := by
  have left {n p} (np : Rd_entry_d n p q) : ∃ i j, Rd_entry_d n i x ∧ KPair_d M p i j := by
    obtain_dep ⟨v,nv,vp⟩ := (rec.2 n p).mp np
    obtain_dep ⟨i,j,c,l,r,il,lv,jr,pr⟩ := read v p vp
    obtain_dep ⟨u,y,nu,ny,uv⟩ := (zip n v).mp nv
    have nl := (kpair_injective_l M uv lv).1 ▸ nu
    obtain_dep ⟨d,_,t,ht,lt⟩ := (letters l).mp (fw.output_mem_of_pairMember nl)
    have hj := (kpair_injective_l M lt il).2 ▸ ht
    obtain_dep ⟨m,_,s,_,tm⟩ := (aux j).mp hj
    exact ⟨i,r,((cols.rows n i m s).mp ⟨l,j,nl,il,tm⟩).1,pr⟩
  refine ⟨cols.real,fun n i => ⟨?_,?_⟩⟩
  · intro ni
    obtain_dep ⟨p,_,np⟩ := fq.2.2 n (cols.real.input_mem_of_pairMember ni)
    obtain_dep ⟨j,q,nj,hq⟩ := left np
    exact ⟨p,q,np,(cols.real.1.2 n j i nj ni) ▸ hq⟩
  · rintro ⟨p,q,np,ip⟩
    obtain_dep ⟨j,r,nj,jp⟩ := left np
    exact (kpair_injective_l M jp ip).1 ▸ nj

/-- 把同一实际纤维积重括号，得到以实数为第一坐标的通常投影。
    该投影等价于存在原同步枝，其标记所选的下降塔可数完备。 -/
theorem Td_fiber_product_d.projection_l
    {ω o V Y H F₀ T G Gₘ U₀ P H' T' A Q J S f x : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (prod : Td_fiber_product_d Z ω o μ.Y V Y H F₀ T G Gₘ U₀ P H' T')
    (sync : Td_sync_tree_d Z ω μ p A V F₀ T) (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct I P V Y) (space : Fseq_space_d I ω P H')
    (words : Fseq_space_d I ω Q J) (bij : M.IsSetBijectionFromTo I f P Q)
    (read : ∀ u v, Rd_entry_d u v f → ∃ i j c l r,
      KPair_d M l i j ∧ KPair_d M u l c ∧ KPair_d M r j c ∧ KPair_d M v i r)
    (pull : Tr_pull_d I f H' S T')
    : Tp_projection_d I ω ω Q J S x ↔
      ∃ w h k, M.IsSetFunctionFromTo I w ω V ∧ Branch_d F₀ T w ∧
        Td_sync_columns_d Z ω μ.Y w x h k ∧ Td_thread_complete_d Z ω o μ.Y Y H h Gₘ U₀ := by
  let kp := ZF.modelsKP Z
  constructor
  · rintro ⟨q,fq,path,real⟩
    obtain_dep ⟨g,ig,inverse⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
    obtain_dep ⟨b,fb,qb⟩ := ZF.fseq_compose_l I Z ig.1.1 fq
    have bq := td_recode_inverse_l Z ig.1 (fun u v => (inverse v u).symm) fq fb qb
    have bp := (pull.branch_l I Z hw bij.1.1 space words fb bq).mpr path
    obtain_dep ⟨d,e,fd,fe,rows⟩ := cl_pair_maps_l Z pair
    obtain_dep ⟨w,fw,bw⟩ := ZF.fseq_compose_l I Z fd fb
    obtain_dep ⟨a,fa,ba⟩ := ZF.fseq_compose_l I Z fe fb
    have zip := td_zip_of_recode_l Z pair fd fe rows fb bw ba
    obtain_dep ⟨x',h,k,cols⟩ := sync.split_l Z fw
    have left := td_fiber_left_l Z read fq fw sync.aux sync.alphabet bq zip cols
    have eq := real.1.1.1.eq_of_pairMember_iff Z.1 left.1.1.1 (fun i v => (real.2 i v).trans (left.2 i v).symm)
    subst x'
    obtain_dep ⟨wp,complete⟩ := (prod.branch w x h k fw cols).mpr
      ⟨b,a,fn0_of_function_l kp fb,fn0_of_function_l kp fa,zip,bp⟩
    exact_pack ⟨w,h,k,fw,wp,cols,complete⟩
  · rintro ⟨w,h,k,fw,wp,cols,complete⟩
    obtain_dep ⟨b,a,fb,fa,zip,bp⟩ := (prod.branch w x h k fw cols).mp ⟨wp,complete⟩
    have bf := fn0_function_l kp fb
    obtain_dep ⟨q,fq,bq⟩ := ZF.fseq_compose_l I Z bij.1.1 bf
    exact ⟨q,fq,(pull.branch_l I Z hw bij.1.1 space words bf bq).mp bp,
      td_fiber_left_l Z read fq fw sync.aux sync.alphabet bq zip cols⟩

end YesMetaZFC.SetTheory.LargeCardinal
