import YesMetaZFC.SetTheory.Pmax.Condition.HistoryCommonPrefix
import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck

/-! # 运输完整档案时逐点保留遗传可数的历史行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 原过渡表的边在两个索引及图取代入值后保持。 -/
theorem co_map_move_l {ω c d X Y R S j G G' i i' k k' f f' : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (gg : Rd_entry_d G G' j) (ii : Rd_entry_d i i' j) (kk : Rd_entry_d k k' j) (ff : Rd_entry_d f f' j) :
    It_map_d G i k f ↔ It_map_d G' i' k' f' := by
  let ρ : Env M 4 := ⟨fun n => [G,i,k,f].get n,fun _ => G⟩
  let η : Env M 4 := ⟨fun n => [G',i',k',f'].get n,fun _ => G'⟩
  let φ := it_map0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have h := smap_delta_l I Z hw xt yt mx my map φ (it_map0_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (it_map0_delta_l ..) ρ η (Fin.cases gg (Fin.cases ii (Fin.cases kk (Fin.cases ff (fun n => Fin.elim0 n)))))
  have read (ξ : Env M 4) := it_map0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  exact it_map0_iff_l.symm.trans ((read ρ).symm.trans (h.trans ((read η).trans it_map0_iff_l)))

/-- 对上方模型内部可数的旧行，档案运输保留原模型码、所有入边与原滤子。 -/
theorem co_transport_counted_prefix_l {ω c d X Y R S e α T N G H B z κ J l N' G' H' : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y e)
    (wX : M.mem ω X) (lα : M.mem l α)
    (a : It_diagram_d I ω α T N G) (lin : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (cert : Co_history_eval0_d B α T N G H z κ J)
    (nn : Rd_entry_d N N' e) (gg : Rd_entry_d G G' e) (hh : Rd_entry_d H H' e)
    (models : M.IsSetFunction I N') (arrows : M.IsSetFunction I G') (filters : M.IsSetFunction I H')
    (index : ∀ i, M.mem i l → Rd_entry_d i i e)
    (count : ∀ i c D V, M.mem i l → Rd_entry_d i c N → Smdl_d I c D V →
      ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f D ω)
    (shape : ∀ i U, Rd_entry_d i U H → ∃ k, M.SuccessorOf i k) :
    ∀ i, M.mem i l → Co_history_stage_same_d i N N' G G' H H' ∧
      ∀ b D V, Rd_entry_d i b N → Smdl_d I b D V → ∀ x, M.mem x D → Rd_entry_d x x e := by
  obtain ⟨⟨_,nB,_,_,_,_⟩,chart,_,uf,succ,_⟩ := cert
  have active {i} (il : M.mem i l) := a.order.ordinal.transitive l lα i il
  have fixed {i b D V} (il : M.mem i l) (ib : Rd_entry_d i b N) (sm : Smdl_d I b D V) :
      M.mem D X ∧ Rd_entry_d D D e ∧ (∀ x, M.mem x D → Rd_entry_d x x e) ∧ Rd_entry_d b b e := by
    have bX := (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember nn) ib).2
    have coords := sm.1.mem_l M xt bX
    obtain ⟨A,_,W,_,c',_⟩ := chart i (active il) b (nB.bound_l ib).2 ib
    obtain ⟨tr,sm'⟩ := (co_member0_iff_l K).mp c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm sm'.1
    obtain ⟨f,fX,fi⟩ := count i b D V il ib sm
    obtain ⟨aa,point,_⟩ := map.countable_fixed_l Z hw xt yt mx my wX coords.1 tr fX fi
    have rel : M.IsSetRelationOn I V D := ⟨sm.2.2.1,fun x y xy =>
      let h := (sm'.2 x y).mp xy; ⟨h.1,h.2.1⟩⟩
    have ww := map.fixed_relation_l Z hw xt yt mx my aa point coords.2 rel
    exact ⟨coords.1,aa,point,map.fixed_pair_l Z hw xt yt mx my bX sm.1 aa ww⟩
  have filterFix {i U} (il : M.mem i l) (iu : Rd_entry_d i U H) : Rd_entry_d U U e := by
    obtain ⟨k,sk⟩ := shape i U iu
    have ki := sk.predecessor_mem
    obtain ⟨b,_,D,_,V,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_,kb,co,_,_,_,_,_,_,iu',raw,_⟩ := succ i (active il) k ki sk
    obtain ⟨_,sm⟩ := (co_member0_iff_l K).mp co
    obtain ⟨_,aa,point,_⟩ := fixed ((a.order.ordinal.mem lα).transitive i il k ki) kb sm.1
    obtain ⟨q,_,gen⟩ := raw
    have eq := (uf.function_l K).2 i u U iu' iu
    subst U
    exact map.fixed_subset_l Z hw xt yt mx my aa point
      (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember hh) iu').2 gen.2.1
  intro i il
  refine ⟨?_,fun b D V ib sm => (fixed il ib sm).2.2.1⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,D,V,ib,sm⟩ := a.model_l Z (active il)
    have ib' := (map.entry_l Z hw xt yt mx my (index i il) (fixed il ib sm).2.2.2 nn).mp ib
    exact fun c => ⟨fun ic => (a.model_function.2 i b c ib ic) ▸ ib',fun ic => (models.2 i b c ib' ic) ▸ ib⟩
  · intro k ki f
    have kl := ki.elim (fun eq => eq.symm ▸ il) ((a.order.ordinal.mem lα).transitive i il k)
    have order : Rd_entry_d k i T := ki.elim (fun eq => eq.symm ▸ a.order.refl i (active il)) (lin k i (active il))
    obtain ⟨g,kg⟩ := a.map_l Z order
    obtain ⟨b,D,V,kb,sm⟩ := a.model_l Z (active kl)
    obtain ⟨b',D',V',ib,sm'⟩ := a.model_l Z (active il)
    obtain ⟨_,t,point,_⟩ := fixed kl kb sm
    obtain ⟨dx,_,point',_⟩ := fixed il ib sm'
    have fn := (a.elementary k i g b D V b' D' V' kg kb ib sm sm').1.1
    have gX : M.mem g X := by
      obtain ⟨p,_,pg⟩ := kg
      exact (rd_entry_transitive_l xt (map.1.1.input_mem_of_pairMember gg) pg).2
    have fix := map.fixed_function_l Z hw xt yt mx my t point dx gX (fn0_of_function_l K fn)
      (fun x y xy => point' y (fn.output_mem_of_pairMember xy))
    have kg' := (co_map_move_l Z hw xt yt mx my map gg (index k kl) (index i il) fix).mp kg
    exact ⟨fun h => a.map_unique_l Z kg h ▸ kg',fun h => by
      obtain ⟨p,tag,pg⟩ := kg'
      obtain ⟨q,tag',qh⟩ := h
      exact (arrows.2 p g f pg (kpair_unique_l M Z.1 tag' tag ▸ qh)) ▸ kg⟩
  · intro U
    constructor
    · intro iu
      exact (map.entry_l Z hw xt yt mx my (index i il) (filterFix il iu) hh).mp iu
    · intro iu
      let φ := rd_entry0_m (.bound (2 : Fin 3)) .newest (.bound 1)
      let ρ : Env M 2 := ⟨Fin.cases H (fun _ => i),fun _ => i⟩
      let η : Env M 2 := ⟨Fin.cases H' (fun _ => i),fun _ => i⟩
      have back := map.exists_delta_l Z hw xt yt mx my φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
        (rd_entry0_delta_l ..) ρ η (Fin.cases hh (fun _ => index i il))
      have uY := (rd_entry_transitive_l yt (map.1.1.output_mem_of_pairMember hh) iu).2
      obtain ⟨v,_,iv⟩ := back.mpr ⟨U,uY,(rd_entry0_sat_l Z.1 ..).mpr iu⟩
      have iv₀ : Rd_entry_d i v H := (rd_entry0_sat_l Z.1 ..).mp iv
      have iv' := (map.entry_l Z hw xt yt mx my (index i il) (filterFix il iv₀) hh).mp iv₀
      exact filters.2 i v U iv' iu ▸ iv₀

end YesMetaZFC.SetTheory.Pmax
