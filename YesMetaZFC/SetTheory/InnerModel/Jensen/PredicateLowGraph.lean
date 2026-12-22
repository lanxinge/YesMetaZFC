import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalHereditary

/-! # 旧层中逐点取回低值部分的整张图

对一个源内函数 f，取 f ∩ (D × V)。限制图的每个元素已在 V，
再以第一坐标编号即可将整张图收回 V。V 与源相等时直接取 f。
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

private set_predicate Ra_input_label_d / ra_input_label_m (D V g i p) in M :=
  ⟪∃ x ∈ D, ∃ y ∈ V, kpair0_sat_l(p,x,y) ∧ rd_entry0_sat_l(x,i,g)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Ra_power_cut_d.low_graph_l (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (lv : Ja_value_d A θ V) (ht : Ra_height_d θ V)
    (kt : M.mem κ θ) (num : Ra_local_size_d κ θ V)
    (cut : Ra_power_cut_d A θ V κ α X) (dv : M.mem D V) (fx : M.mem f X)
    (fn : Fn0_d D X f) :
    ∃ Q, M.mem Q V ∧ (∀ p, M.mem p Q → M.mem p f) ∧
      ∀ x y, Rd_entry_d x y Q ↔ Rd_entry_d x y f ∧ M.mem y V := by
  rcases KP.ordinal_trichotomy_l k lim.1 cut.ordinal with eq | ta | at'
  · have same := ja_value_unique_l K cut.level (eq ▸ lv)
    exact ⟨f,same ▸ fx,fun _ h => h,fun _ _ => (and_iff_left_of_imp
      (fun h => same ▸ (fn.bound_l h).2)).symm⟩
  · have inc := ja_value_mono_l K cut.above lv cut.level
    have vx := ja_value_mem_l K ta lv cut.level
    have tv := ja_value_trans_l K lv
    have cx := (ja_value_closed_l K cut.ordinal cut.level).1
    obtain_dep ⟨P,px,prod⟩ := ja_prod_l k cx (inc _ dv) vx
    obtain_dep ⟨L,ll,remove⟩ := cx.exists_l k .diff fx px fx
    obtain_dep ⟨Q,qx,cap⟩ := cx.exists_l k .diff fx ll fx
    have row p : M.mem p Q ↔ M.mem p f ∧ M.mem p P := by
      exact (cap p).trans (and_congr_right fun pf => (not_congr
        ((remove p).trans (and_iff_right pf))).trans Classical.not_not)
    have pair p (pq : M.mem p Q) := (prod p).mp ((row p).mp pq).2
    have sub : M.MemberSubset Q V := by
      intro p pq
      obtain_dep ⟨x,xd,y,yv,tag⟩ := pair p pq
      have xv := tv D dv x xd
      exact (ja_value_closed_l K lim.1 lv).1 .opair x y x xv yv xv p (rd_opair_value_l Z.1 tag)
    refine ⟨Q,?_,fun p h => ((row p).mp h).1,?_⟩
    · obtain_dep ⟨T,g,_,tr,dt,gv,inj⟩ := ja_container_l Z hw lim lv ht kt num dv
      let φ : Delta0BinarySchema 3 := {
        code := closedₛ ra_input_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
        delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
      let η : Env M 3 := ⟨fun i => [D,V,g].get i,fun _ => V⟩
      have sat i p : φ.denote η i p ↔ Ra_input_label_d D V g i p := readₛ ra_input_label_sat_l Z.1 ..
      obtain_dep ⟨h,hx,func,read⟩ := ja_uniform_l Z cut.ordinal cut.level qx (inc _ ((ht _).mp kt).1) φ η
        (Fin.cases (inc _ dv) (Fin.cases vx (Fin.cases (inc _ gv) (fun i => i.elim0)))) (by
          intro p pq
          obtain_dep ⟨x,xd,y,yv,tag⟩ := pair p pq
          obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x (tr D dt _ xd)
          exact ⟨i,ik,(sat _ _).mpr ⟨x,xd,y,yv,tag,xi⟩⟩)
      apply cut.small_l Z hw lk lim lv ht kt num qx sub hx
      refine ⟨fn0_function_l k func,?_⟩
      intro p q i pi qi
      obtain_dep ⟨x,_,y,_,p₀,xi⟩ := (sat _ _).mp (read p i pi)
      obtain_dep ⟨u,_,v,_,q₀,ui⟩ := (sat _ _).mp (read q i qi)
      obtain rfl := inj.2 x u i xi ui
      obtain rfl := (fn0_function_l k fn).1.2 x y v ⟨p,p₀,((row _).mp (func.bound_l pi).1).1⟩
        ⟨q,q₀,((row _).mp (func.bound_l qi).1).1⟩
      exact kpair_unique_l M Z.1 p₀ q₀
    · intro x y
      constructor
      · rintro ⟨p,t,pq⟩
        exact ⟨⟨p,t,((row _).mp pq).1⟩,(t.mem_l M tv (sub _ pq)).2⟩
      · rintro ⟨⟨p,t,pf⟩,yv⟩
        exact ⟨p,t,(row _).mpr ⟨pf,(prod _).mpr ⟨x,(fn.bound_l ⟨p,t,pf⟩).1,y,yv,t⟩⟩⟩
  · exact (KP.mem_irrefl_d k α (cut.above _ at')).elim

end YesMetaZFC.SetTheory.InnerModel
