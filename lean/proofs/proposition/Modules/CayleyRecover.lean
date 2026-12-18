import CayleyMerge

namespace CayleySplit

theorem covers_unique {p q : ℕ} {u : List ℕ} (hp : Covers p u) (hq : Covers q u) : p = q := by
  apply Nat.le_antisymm
  · by_contra! h
    exact Nat.lt_irrefl q ((hq q).mp ((hp q).mpr h))
  · by_contra! h
    exact Nat.lt_irrefl p ((hp p).mp ((hq p).mpr h))

theorem first_top {u v : List ℕ} {M : ℕ} (h : ∀ a ∈ u, a < M) :
    (u ++ M :: v).idxOf M = u.length := by
  have hm : M ∉ u := fun hm => (Nat.lt_irrefl M) (h M hm)
  rw [List.idxOf_append_of_notMem hm]
  simp

theorem recover_parts {u v u' v' : List ℕ} {M M' : ℕ}
    (h : u ++ M :: v = u' ++ M' :: v')
    (hM : Covers (M+1) (u ++ M :: v))
    (hM' : Covers (M'+1) (u' ++ M' :: v'))
    (hu : ∀ a ∈ u, a < M) (hu' : ∀ a ∈ u', a < M') :
    M = M' ∧ u = u' ∧ v = v' := by
  have hm' := covers_unique hM (h ▸ hM')
  have hm : M = M' := by omega
  subst M'
  have hlen : u.length = u'.length := by
    rw [← first_top (v := v) hu, ← first_top (v := v') hu', h]
  have hp := congrArg (List.take u.length) h
  have htake : u = u' := by
    simpa [hlen.symm] using hp
  subst u'
  exact ⟨rfl,rfl,(List.cons.inj (List.append_cancel_left h)).2⟩

theorem shifted_unique {v v' : List ℕ} {q q' d d' : ℕ}
    (hv : Covers q v) (hv' : Covers q' v') (h : v.map (d+·) = v'.map (d'+·))
    (hq : 0 < q) :
    d = d' ∧ q = q' ∧ v = v' := by
  have hnon : v ≠ [] := by
    intro hn
    have : q = 0 := covers_empty (hn ▸ hv)
    omega
  have hq' : 0 < q' := by
    by_contra! hbad
    have he : q' = 0 := by omega
    subst q'
    have hvnil := covers_zero hv'
    rw [hvnil] at h
    simp at h
    exact hnon h
  have hdmem : d ∈ v.map (d+·) := (mem_shift v q d d hv).mpr (by omega)
  have hd'mem : d' ∈ v'.map (d'+·) := (mem_shift v' q' d' d' hv').mpr (by omega)
  have hd₁ := ((mem_shift v' q' d' d hv').mp (h ▸ hdmem)).1
  have hd₂ := ((mem_shift v q d d' hv).mp (h.symm ▸ hd'mem)).1
  have hd : d = d' := by omega
  subst d'
  have hvv : v = v' := by
    have he := congrArg (List.map (· - d)) h
    simpa [List.map_map,Function.comp_def] using he
  subst v'
  exact ⟨rfl,covers_unique hv hv',rfl⟩

theorem unmerge_unique {u v u' v' : List ℕ} {p q p' q' : ℕ} {g t g' t' : Bool}
    (hu : Covers p u) (hv : Covers q v) (hau : Avoid u) (hav : Avoid v)
    (hu' : Covers p' u') (hv' : Covers q' v') (hau' : Avoid u') (hav' : Avoid v')
    (hflags : validFlags p q g t) (hflags' : validFlags p' q' g' t')
    (he : u ++ top p q g t :: v.map (offset p g+·) =
      u' ++ top p' q' g' t' :: v'.map (offset p' g'+·)) :
    u = u' ∧ v = v' ∧ p = p' ∧ q = q' ∧ g = g' ∧ t = t' := by
  obtain ⟨hcov,_,hpre,_⟩ := merge_cover_avoid hu hv hau hav g t hflags
  obtain ⟨hcov',_,hpre',_⟩ := merge_cover_avoid hu' hv' hau' hav' g' t' hflags'
  obtain ⟨htop,huu,hvv⟩ := recover_parts he hcov hcov' hpre hpre'
  subst u'
  have hpp := covers_unique hu hu'
  subst p'
  by_cases hq : q = 0
  · subst q
    have hvnil := covers_zero hv
    subst v
    have hvnil' : v' = [] := by simpa using hvv.symm
    subst v'
    have hq' := covers_empty hv'
    subst q'
    have hg := hflags.1 rfl
    have hg' := hflags'.1 rfl
    simp_all
  · obtain ⟨hoff,hqq,hvve⟩ := shifted_unique hv hv' hvv (Nat.pos_of_ne_zero hq)
    subst q'
    subst v'
    have hg : g = g' := by
      by_cases hp : p = 0
      · exact (hflags.2.1 hp).trans (hflags'.2.1 hp).symm
      · unfold offset Bool.valNat at hoff
        cases g <;> cases g' <;> (simp at hoff ⊢) <;> omega
    subst g'
    have ht : t = t' := by
      unfold top at htop
      simp only [hq,ite_false,Bool.valNat] at htop
      cases t <;> cases t' <;> (simp at htop ⊢) <;> omega
    simp [ht]

end CayleySplit
