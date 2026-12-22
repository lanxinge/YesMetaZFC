import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalCardinal

/-! # 旧参数集上的所有单值 Σ₁ 定义

给定高层中的默认参数 p 和任一旧集合 D。若没有短 club，则以 D 的任意
有限列作实参、以 p 作默认值，在高层上唯一指定且落在 ν 中的序数有共同上界。
公式码和参数列的长度均可随输出变化。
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

variable (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (ht : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (hs : Spred_d I c X B R)
    (cl : Ra_closed_d B X) (px : M.mem p X)
include hw lim lu ht kn num cut hs cl px

theoremₛ Ra_power_cut_d.names_bound_l (du : M.mem D U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ b, M.mem b ν ∧ ∀ y, M.mem y ν → ∀ w, M.mem w D → Rnm_name_d k X B p w y → M.mem y b := by
  have ux := ja_value_mono_l K cut.above lu cut.level
  have tx := ja_value_trans_l K cut.level
  obtain_dep ⟨μ,mn,mk,_,lm,low⟩ := Ra_local_size_d.cardinal_l Z hw lim.1 lu lim (fun i h => ((ht i).mp h).1) kn num
  obtain_dep ⟨T,f,_,tr,dt,fu,inj⟩ := ja_container_l Z hw lim lu ht mn low du
  obtain_dep ⟨H,amen,read⟩ := rnm_packets_l Z hs hw cut.ordinal cut.level cl px (ux _ fu)
  rcases (cut.shrink_l mk).witness_bound_l Z hw lm lim lu ht mn low amen with club | ⟨b,bn,bound⟩
  · exact .inl (club.imp fun _ h => h.mono_l mk)
  refine .inr ⟨b,bn,?_⟩
  intro y yn w wd name
  obtain_dep ⟨i,ik,wi⟩ := inj.1.2.2 w (tr D dt w wd)
  have ix := ux _ ((ht i).mp (lim.1.transitive _ mn _ ik)).1
  have yx := ux _ ((ht y).mp yn).1
  have wx := ux _ (ja_value_trans_l K lu D du w wd)
  refine bound i y ik yn ((read i y ix yx).mpr ⟨w,wx,wi,name.1⟩) ?_
  intro z v vx vh pack
  have zx := (pack.local_l tx vx).2.1
  obtain_dep ⟨u,_,ui,val⟩ := (read i z ix zx).mp ⟨v,vx,vh,pack⟩
  obtain rfl := inj.2 w u i wi ui
  exact name.2 _ zx val

theoremₛ Ra_power_cut_d.sigma_bound_l (du : M.mem D U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
    ∃ b, M.mem b ν ∧ ∀ y, M.mem y ν → ∀ a n F r i m s, Ss1_formula_d I ω a n F r →
      M.mem i ω → M.mem m ω → M.IsSetFunctionFromTo I s m D →
      (∀ z, M.mem z X → (Ssk_wit_d I ω c X p a i s z ↔ z = y)) → M.mem y b := by
  obtain_dep ⟨δ,dn,Y,ly,dy⟩ := (ja_limit_l K lim lu D).mp du
  have yu := ja_value_mem_l K dn ly lu
  rcases cut.names_bound_l Z hw lim lu ht kn num hs cl px yu with club | ⟨b,bn,bound⟩
  · exact .inl club
  refine .inr ⟨b,bn,?_⟩
  intro y yn a n F r i m s ha iw mw fn uniq
  have ux := ja_value_mono_l K cut.above lu cut.level
  have yx := ux _ ((ht y).mp yn).1
  have sub : M.MemberSubset Y X := fun x xy => ux _ (ja_value_trans_l K lu _ yu _ xy)
  obtain_dep ⟨w,wy,name⟩ := rnm_program_name_l Z hw cut.ordinal cut.level hs cl
    (ja_value_closed_l K (lim.1.mem dn) ly).1 (ja_nat_subset_l Z hw ly dy)
    (ja_value_trans_l K ly D dy) sub px yx ha iw mw fn uniq
  exact bound y yn w wy name

end YesMetaZFC.SetTheory.InnerModel
