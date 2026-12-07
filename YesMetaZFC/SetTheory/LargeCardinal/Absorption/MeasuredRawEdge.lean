import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredEdge
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Reflection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyBranchLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CollapseActivity

/-! # 传递父节点的原关系吸收后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 直接使用活动边保存的原商和常值箭头。已选返回图先给出良基性，
再将原关系后继坍塌并搬运返回图，所用扩展器与原操作一致。 -/
theorem It_active_d.return_collapse_l
    {ω c d b j p κ L F X R Y S K K' N T w V W η π : M.Domain}
    (owner : Ep_source_d I ω ω K X R) (parent : Ep_source_d I ω ω K' Y S)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (power : Sc_power_d X)
    (payload : It_payload_d p κ L F) (active : It_active_d Z ω c d b j p)
    (mn : Smdl_d I b N T) (mv : Smem_d I w V W) (ret : Smap_d I ω b w N V η)
    (square : It_comp_d j η π) :
    ∃ K₀, Ep_source_d I ω κ K₀ Y S ∧ Em_source_d ω κ L Y F ∧ Ec_source_d I ω κ L Y F ∧
      Ea_atoms_d ω κ L F ∧ En_source_d ω κ L Y F ∧ M.IsOrdinal κ ∧ M.IsOrdinal L ∧
    ∃ a N₁ T₁ i τ f, Smem_d I a N₁ T₁ ∧ M.TransitiveSet N₁ ∧ It_ultra_d I ω κ L F d a i ∧
      Smap_d I ω b a N N₁ f ∧ M.IsSetBijectionFromTo I f N N₁ ∧ Smap_d I ω a w N₁ V τ ∧
      It_comp_d j f i ∧ It_comp_d f τ η ∧ It_comp_d i τ π := by
  have hw := owner.omega
  let kp := ZF.modelsKP Z
  obtain_dep ⟨loc,agree,K₀,J,O,Z₀,A,q,T₀,T₂,r,N₀,T',source,system,limit,model,ji,constants⟩ :=
    active.system_l Z owner parent mx my payload
  obtain_dep ⟨en,et⟩ := smdl_unique_l I model mn
  subst N₀ T'
  have family := (loc.measures_l Z hw (owner.read_source_l Z) ⟨c,mx⟩ owner.theory
    (fun _ D _ hD _ => power D hD)).transfer_l agree
  have coherent := (loc.coherent_l Z (owner.read_source_l Z) ⟨c,mx⟩).transfer_l Z agree
  have atoms := loc.atoms_l Z (owner.read_source_l Z) ⟨c,mx⟩
  have ord := loc.ordinals_l kp owner.transitive ⟨c,mx⟩
  obtain ⟨K₁,ow⟩ := owner.rebase_l loc.2.1 source.below
    (sc_ordinal_small_l Z hw owner.transitive mx owner.theory loc.2.1 ord.1)
  have normal := (loc.normal_l Z (owner.read_source_l Z) ⟨c,mx⟩).transfer_l Z ow source
    (fun n D A hn hD sub h => (agree n D A hn hD sub).mpr h)
  have wf := wf_of_map_l Z ((it_wf_mem_l kp mv).read_l I mv.1) (fn0_of_function_l kp ret.1.1)
    (fun x y u v xy xu yv => (ret.relation_l I Z hw mn mv.1 xu yv).mp xy)
  have ext : Wc_ext_d Y S := rf_ext_mem_l I Z.1 parent.transitive my
  obtain_dep ⟨N₁,f,g,a,T₁,nt,wc,bj,m,ef,_,inv,eg⟩ :=
    wc_smaps_l Z hw mn wf (ji.extensional_l Z hw my.1 mn ext)
  obtain_dep ⟨i,ip,comp₁⟩ := it_comp_elementary_l Z ji ef
  obtain_dep ⟨τ,tp,back⟩ := it_comp_elementary_l Z eg ret
  have back' : It_comp_d f τ η := by
    refine ⟨ret.1.1.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨v,_,xv⟩ := ef.1.1.2.2 x (ret.1.1.input_mem_of_pairMember xy)
      exact ⟨v,xv,(back.2 v y).mpr ⟨x,(inv x v).mpr xv,xy⟩⟩
    · rintro ⟨v,xv,vy⟩
      obtain_dep ⟨u,vu,uy⟩ := (back.2 v y).mp vy
      exact bj.1.2 x u v xv ((inv u v).mp vu) ▸ uy
  exact_pack ⟨K₀,source,family,coherent,atoms,normal,ord.1,ord.2,a,N₁,T₁,i,τ,f,m,nt,
    ⟨Y,S,N₁,T₁,J,O,Z₀,A,q,T₀,T₂,r,b,N,T,j,f,my,m,system,limit,mn,wc,bj,ef,ji,constants,ip,comp₁⟩,
    ef,bj,tp,comp₁,back',comp₁.assoc_l back' square⟩


/-- 原关系活动边在真实高层秩目标上完成测度复制。源侧正规测度随
同一个后继进入新模型，原后继经坍塌后正是其低秩段。 -/
theorem It_active_d.measured_raw_return_l
    {ω c d b j p κ L F X R Y S K K' N T w V W η π
      e U R₀ c₀ P S₀ σ α κ₀ m₀ : M.Domain}
    (owner : Ep_source_d I ω ω K X R) (parent : Ep_source_d I ω ω K' Y S)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (power : Sc_power_d X)
    (payload : It_payload_d p κ L F) (active : It_active_d Z ω c d b j p)
    (mn : Smdl_d I b N T) (mv : Smem_d I w V W) (vt : M.TransitiveSet V)
    (ret : Smap_d I ω b w N V η) (square : It_comp_d j η π)
    (mp : Smem_d I c₀ P S₀) (pt : M.TransitiveSet P)
    (k u : (smdl_structure_l I (R := S₀) mp.1.2.1).Domain) (measure : Nm_measure_d k u)
    (yP : M.mem Y P) (rank : Vr_d P k.val Y)
    (mt : Smem_d I e U R₀) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (map : Smap_d I ω c₀ e P U σ) (kk : Rd_entry_d k.val κ₀ σ) (uu : Rd_entry_d u.val m₀ σ)
    (reg : M.IsRegularCardinal I κ₀) (cut : M.IsRestrictionOf I π σ Y) :
    ∃ a N₁ T₁ i τ f, Smem_d I a N₁ T₁ ∧ M.TransitiveSet N₁ ∧
      Smap_d I ω b a N N₁ f ∧ M.IsSetBijectionFromTo I f N N₁ ∧ Smap_d I ω a w N₁ V τ ∧
      It_comp_d j f i ∧ It_comp_d f τ η ∧
    ∃ l P₁ S₁ I₁ τ₁, ∃ m₁ : Smem_d I l P₁ S₁, M.TransitiveSet P₁ ∧
      Smap_d I ω c₀ l P P₁ I₁ ∧ Smap_d I ω l e P₁ U τ₁ ∧ It_comp_d I₁ τ₁ σ ∧
      M.mem N₁ P₁ ∧ M.IsRestrictionOf I i I₁ Y ∧ M.IsRestrictionOf I τ τ₁ N₁ ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := S₁) m₁.1.2.1).Domain,
      Rd_entry_d k₁.val κ₀ τ₁ ∧ Rd_entry_d u₁.val m₀ τ₁ ∧ Vr_d P₁ k₁.val N₁ ∧ Nm_measure_d k₁ u₁ := by
  obtain_dep ⟨K₀,source,family,coherent,atoms,normal,ordκ,ordL,a,N₁,T₁,i,τ,f,ml,lt,ultra,ef,bj,rl,cf,cr,comp⟩ :=
    active.return_collapse_l hZFC owner parent mx my power payload mn mv ret square
  have hw := owner.omega
  have ut := v_transitive_l I rankU
  have wP := pt Y yP ω parent.omega_mem
  have wU := map.1.1.output_mem_of_pairMember (map.omega_l I Z hw pt ut mp mt wP)
  have wα := ZF.v_ordinal_height_l Z rankU (hw.isOrdinal (ZF.modelsKP Z)) wU
  obtain_dep ⟨K₁,R₁,full⟩ := ic_regular_model_l hZFC hw wα regU rankU
  obtain ⟨e₁,mt₁⟩ := full.source.code
  obtain_dep ⟨_,er⟩ := smem_unique_l I Z.1 mt₁ mt
  subst R₁
  obtain ⟨K₂,high⟩ := full.source.pull_l Z pt wP mp mt map
    (pt Y yP κ source.cardinal_mem) ordκ source.below
  obtain_dep ⟨l,P₁,S₁,I₁,τ₁,m₁,trans,up,back,commute,nP,ic,tc,_,k₁,u₁,_,_,kr,ur,vr,_,nm⟩ :=
    ultra.measured_return_l hZFC source my ml family coherent atoms normal ordκ ordL high mp k u
      measure yP rank mt ut map kk uu reg mv vt rl comp cut
  exact_pack ⟨a,N₁,T₁,i,τ,f,ml,lt,ef,bj,rl,cf,cr,l,P₁,S₁,I₁,τ₁,m₁,trans,
    up.elementary_l Z mp.1 m₁.1,back,commute,nP,ic,tc,k₁,u₁,kr,ur,vr,nm⟩


/-- 同一次工作复制给出原树所有节点的良基性。每个原关系节点因此有
实际传递塌缩和双向初等图，包含不在已选返回枝上的扩展器所属节点。 -/
theorem It_copyable_d.node_collapse_l {ω c X R o α V a S π T Q G E : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (copy : It_copyable_d Z ω c T Q G E)
    (mx : Smdl_d I c X R) (mv : Smem_d I a V S) (map : Smap_d I ω c a X V π)
    (rank : V_d I α V) (lim : M.IsLimitOrdinal α) (ho : ∀ x, ¬ M.mem x o) :
    ∀ i b A B, Rd_entry_d i b Q → Smdl_d I b A B →
      ∃ N f g d W, Smem_d I d N W ∧ M.TransitiveSet N ∧ Wc_graph_d A B f ∧
        M.IsSetBijectionFromTo I f A N ∧ Smap_d I ω b d A N f ∧
        M.IsSetBijectionFromTo I g N A ∧ Smap_d I ω d b N A g ∧
        ∀ x y, Rd_entry_d x y f ↔ Rd_entry_d y x g := by
  obtain_dep ⟨_,_,_,_,H,Q',_,_,_,_,_,_,hist,_,_⟩ :=
    copy.rank_copy_l hZFC tree mx mv map rank lim ho (D := V)
  intro i b A B ib m
  have hi := (tree.diagram.model_domain i).mpr ⟨b,ib⟩
  obtain_dep ⟨b₀,A₀,V₀,π₀,z,Z₀,α₀,_,ib₀,_,row⟩ := hist.at_l Z hi
  have eb := tree.diagram.model_function.2 i b₀ b ib₀ ib
  subst b₀
  obtain_dep ⟨B₀,R₀,S₀,c₀,K,K',m₀,mt,_,_,_,_,_,_,j⟩ := row
  obtain_dep ⟨ea,er⟩ := smdl_unique_l I m₀ m
  subst A₀ B₀
  have kp := ZF.modelsKP Z
  have wf := wf_of_map_l Z ((it_wf_mem_l kp mt).read_l I mt.1) (fn0_of_function_l kp j.1.1)
    (fun x y u v xy xu yv => (j.relation_l I Z tree.omega m mt.1 xu yv).mp xy)
  obtain_dep ⟨A₁,B₁,_,_,_,m₁,core,_⟩ := (tree.sources i b ib).objects
  obtain_dep ⟨ea,er⟩ := smdl_unique_l I m₁ m
  subst A₁ B₁
  obtain_dep ⟨N,f,g,d,W,nt,wc,bj,mn,ef,bi,iv,eg⟩ := wc_smaps_l Z tree.omega m wf core.ext
  exact_pack ⟨N,f,g,d,W,mn,nt,wc,bj,ef,bi,eg,fun x y => (iv x y).symm⟩


/-- 坍塌图由原节点的关系唯一决定，替换得到一张定义域为内部 ω 的整表。 -/
theorem It_copyable_d.collapse_table_l {ω c X R o α V a S π T Q G E : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (copy : It_copyable_d Z ω c T Q G E)
    (mx : Smdl_d I c X R) (mv : Smem_d I a V S) (map : Smap_d I ω c a X V π)
    (rank : V_d I α V) (lim : M.IsLimitOrdinal α) (ho : ∀ x, ¬ M.mem x o) :
    ∃ C, M.IsSetFunction I C ∧ M.IsDomainOf I ω C ∧
      ∀ i f b A B, Rd_entry_d i f C → Rd_entry_d i b Q → Smdl_d I b A B →
        ∃ N d W, Wc_iso_d A B N f ∧ Smem_d I d N W ∧ Smap_d I ω b d A N f := by
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.existsE (.existsE
    (.conj (rd_entry0_m (.bound 5) (.bound 3) (.bound 6))
      (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1)) (wc_iso_m (.bound 2) (.bound 1) .newest (.bound 4))))))) }
  let ρ : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
  have sat i f : φ.denote ρ i f ↔ ∃ b A B N, Rd_entry_d i b Q ∧ KPair_d M b A B ∧ Wc_iso_d A B N f := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,
      kpair0_sat_l Z.1,wc_iso_sat_l Z.1]
    rfl
  have collapse i b A B (ib : Rd_entry_d i b Q) (mb : Smdl_d I b A B) :
      ∃ f N d W, Wc_iso_d A B N f ∧ Smem_d I d N W ∧ Smap_d I ω b d A N f := by
    obtain_dep ⟨N,f,g,d,W,m,nt,wc,bj,ef,_,_,_⟩ := copy.node_collapse_l hZFC tree mx mv map rank lim ho i b A B ib mb
    have fn := fn0_of_function_l (ZF.modelsKP Z) bj.1.1
    exact_pack ⟨f,N,d,W,⟨nt,fn,bj.2,fun x _ y _ z _ => bj.1.2 x y z,
      fun x _ y _ z _ w _ => wc.member_l fn bj.1.2⟩,m,ef⟩
  have total i (hi : M.mem i ω) : ∃ f, φ.denote ρ i f := by
    obtain_dep ⟨b,A,B,ib,m⟩ := tree.diagram.model_l Z hi
    obtain_dep ⟨f,N,_,_,iso,_,_⟩ := collapse i b A B ib m
    exact ⟨f,(sat i f).mpr ⟨b,A,B,N,ib,m.1,iso⟩⟩
  have unique i f g (hf : φ.denote ρ i f) (hg : φ.denote ρ i g) : f = g := by
    obtain_dep ⟨b,A,B,N,ib,p,iso⟩ := (sat i f).mp hf
    obtain_dep ⟨b',A',B',N',ib',p',iso'⟩ := (sat i g).mp hg
    have eq := tree.diagram.model_function.2 i b' b ib' ib
    subst b'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    exact iso.graph_unique_l Z iso'
  obtain_dep ⟨D,ds⟩ := ZF.exists_functionalImageOn Z φ ρ ω total (fun i _ => unique i)
  obtain_dep ⟨C,fc,cs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total
    (fun i _ => unique i) (fun i f hi hf => (ds f).mpr ⟨i,hi,hf⟩)
  refine ⟨C,fc.1,fc.2.1,fun i f b A B iF ib mb => ?_⟩
  obtain_dep ⟨g,N,d,W,iso,m,el⟩ := collapse i b A B ib mb
  have eq := unique i g f ((sat i g).mpr ⟨b,A,B,N,ib,mb.1,iso⟩) ((cs i f).mp iF).2
  exact_pack ⟨N,d,W,eq ▸ iso,m,eq ▸ el⟩

/-- 从同一张原树坍塌表读取活动边的三行。所属模型的幂集来自其根
初等图传来的 ZFC，活动证书及常值方块保留原边和原扩展器。 -/
theorem It_tree_d.collapse_activity_l
    {ω a A B α T Q G E o C ξ k η c d b j p σ π ν : M.Domain}
    (tree : It_tree_d Z ω a α T Q G E) (root : Zc_model_d I ω a A B)
    (ho : ∀ x, ¬ M.mem x o)
    (table : ∀ i f b X R, Rd_entry_d i f C → Rd_entry_d i b Q → Smdl_d I b X R →
      ∃ Y e S, Wc_iso_d X R Y f ∧ Smem_d I e Y S ∧ Smap_d I ω b e X Y f)
    (oc : Rd_entry_d ξ c Q) (pc : Rd_entry_d k d Q) (nc : Rd_entry_d η b Q)
    (ox : Rd_entry_d ξ σ C) (px : Rd_entry_d k π C) (nx : Rd_entry_d η ν C)
    (active : It_active_d Z ω c d b j p) :
    ∃ X R Y S N U c' X' R' d' Y' S' b' N' U' κ L F κ' L' F' i p' K,
      Smdl_d I c X R ∧ Smdl_d I d Y S ∧ Smdl_d I b N U ∧
      Smem_d I c' X' R' ∧ Smem_d I d' Y' S' ∧ Smem_d I b' N' U' ∧
      Wc_iso_d X R X' σ ∧ Wc_iso_d Y S Y' π ∧ Wc_iso_d N U N' ν ∧
      Smap_d I ω c c' X X' σ ∧ Smap_d I ω d d' Y Y' π ∧ Smap_d I ω b b' N N' ν ∧
      It_payload_d p κ L F ∧ Rd_entry_d κ κ' σ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
      It_payload_d p' κ' L' F' ∧ It_active_d Z ω c' d' b' i p' ∧
      It_local_d I ω X' R' κ' L' F' ∧ Ea_agree_d ω κ' X' Y' ∧
      Ep_source_d I ω κ' K Y' S' ∧ Em_source_d ω κ' L' Y' F' ∧ Ec_source_d I ω κ' L' Y' F' ∧
      It_ultra_d I ω κ' L' F' d' b' i ∧
      ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j → Rd_entry_d y y' ν → Rd_entry_d x' y' i := by
  obtain_dep ⟨X,R,mx⟩ := tree.diagram.models ξ c oc
  obtain_dep ⟨Y,S,my⟩ := tree.diagram.models k d pc
  obtain_dep ⟨N,U,mn⟩ := tree.diagram.models η b nc
  obtain_dep ⟨X',c',R',cx,mx',fx⟩ := table ξ σ c X R ox oc mx
  obtain_dep ⟨Y',d',S',cy,my',fy⟩ := table k π d Y S px pc my
  obtain_dep ⟨N',b',U',cn,mn',fn⟩ := table η ν b N U nx nc mn
  have hξ := (tree.diagram.model_domain ξ).mpr ⟨c,oc⟩
  obtain_dep ⟨f,hf⟩ := tree.diagram.map_l Z (tree.diagram.order.root_l Z ho ξ hξ)
  have emb := tree.diagram.elementary o ξ f a A B c X R hf (tree.root o ho) oc root.model mx
  have zX := root.map_l Z tree.omega mx emb
  have zX' := zX.map_l Z tree.omega mx'.1 fx
  have power := zX'.power_l Z tree.omega cx.transitive mx'
  obtain_dep ⟨κ,L,F,κ',L',F',i,p',K,pay,kk,ll,ff,pay',edge,loc,agree,source,family,coherent,ultra,square⟩ :=
    active.collapse_l Z (tree.sources ξ c oc) (tree.sources k d pc) mx my mn mx' my' mn' cx cy cn fx fy fn
      (ZF.modelsKP (ZFC.models_zf_l (zX.native_l I Z tree.omega))) power
  exact_pack ⟨X,R,Y,S,N,U,c',X',R',d',Y',S',b',N',U',κ,L,F,κ',L',F',i,p',K,mx,my,mn,
    mx',my',mn',cx,cy,cn,fx,fy,fn,pay,kk,ll,ff,pay',edge,loc,agree,source,family,coherent,ultra,square⟩

end YesMetaZFC.SetTheory.LargeCardinal
