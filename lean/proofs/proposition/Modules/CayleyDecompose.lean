import CayleyRecover

namespace CayleySplit

theorem split_first_mem (w : List ℕ) (M : ℕ) (hm : M ∈ w) :
    ∃ u v : List ℕ, w = u ++ M :: v ∧ M ∉ u := by
  induction w with
  | nil => simp at hm
  | cons a w ih =>
    by_cases h : a = M
    · subst a
      exact ⟨[],w,rfl,by simp⟩
    · have hmw : M ∈ w := by simpa [h,Ne.symm h] using hm
      obtain ⟨u,v,he,hn⟩ := ih hmw
      exact ⟨a::u,v,by simp [he],by simp [h,Ne.symm h,hn]⟩

theorem map_sub_interval {v : List ℕ} {V W : ℕ} (hvw : V ≤ W)
    (hv : ∀ x : ℕ, x ∈ v ↔ V ≤ x ∧ x ≤ W) :
    Covers (W-V+1) (v.map (·-V)) ∧
      (v.map (·-V)).map (V+·) = v := by
  refine ⟨?_,?_⟩
  · intro a
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh := (hv x).mp hx
      omega
    · intro ha
      exact ⟨V+a,(hv _).mpr (by omega),by omega⟩
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    apply List.map_congr_left
    intro x hx
    have hh := (hv x).mp hx
    change V+(x-V) = x
    omega

theorem unshift_avoid {v : List ℕ} {d : ℕ} (hv : Avoid (v.map (d+·))) : Avoid v := by
  intro a b c hca hab hbad
  have hbad' := hbad.map (d+·)
  exact hv (d+a) (d+b) (d+c) (by omega) (by omega) hbad'

theorem unmerge_raw_exists {w : List ℕ} {k : ℕ} (hk : 0 < k)
    (hcov : Covers k w) (haw : Avoid w) :
    ∃ (u v : List ℕ) (p q : ℕ) (g t : Bool),
      Covers p u ∧ Covers q v ∧ Avoid u ∧ Avoid v ∧ validFlags p q g t ∧
      k = top p q g t+1 ∧ w = u ++ top p q g t :: v.map (offset p g+·) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨u,v,he,hno⟩ := split_first_mem w M ((hcov M).mpr (by omega))
  have hpre : ∀ a ∈ u, a < M := by
    intro a ha
    have hmem : a ∈ w := by rw [he]; simp [ha]
    have hlt := (hcov a).mp hmem
    by_contra! hn
    have hEq : a=M := by omega
    exact hno (hEq ▸ ha)
  have hpost : ∀ b ∈ v, b ≤ M := by
    intro b hb
    have hmem : b ∈ w := by rw [he]; simp [hb]
    have hlt := (hcov b).mp hmem
    omega
  have hcov' : Covers (M+1) (u ++ M :: v) := by simpa [he] using hcov
  obtain ⟨hau,hav,hsep⟩ := (avoid_split hpre hpost).mp (he ▸ haw)
  by_cases hvnil : v = []
  · subst v
    have hup : Covers M u := by
      intro a
      constructor
      · exact hpre a
      · intro ha
        have hmem := (hcov' a).mpr (by omega)
        simpa [show a ≠ M by omega] using hmem
    refine ⟨u,[],M,0,false,true,hup,by simp [Covers],hau,hav,?_,?_,?_⟩
    · simp [validFlags]
    · simp [top]
    · simpa [top] using he
  · classical
    have hvfin : v.toFinset.Nonempty := by simpa using hvnil
    let V := v.toFinset.min' hvfin
    let W := v.toFinset.max' hvfin
    have hV : V ∈ v := by simpa [V] using Finset.min'_mem v.toFinset hvfin
    have hW : W ∈ v := by simpa [W] using Finset.max'_mem v.toFinset hvfin
    have hVmin : ∀ x ∈ v, V ≤ x := fun x hx => Finset.min'_le _ _ (by simpa using hx)
    have hWmax : ∀ x ∈ v, x ≤ W := fun x hx => Finset.le_max' _ _ (by simpa using hx)
    have hVW : V ≤ W := hVmin W hW
    have hWM : W ≤ M := hpost W hW
    let q := W-V+1
    have hq : 0 < q := by simp [q]
    by_cases hunil : u = []
    · subst u
      have hV0 : V = 0 := by
        by_contra! hn
        have h0 : 0 ∈ v := by
          have hh := (hcov' 0).mpr (by omega)
          have hm : M ≠ 0 := by omega
          simpa [hm, Ne.symm hm] using hh
        have := hVmin 0 h0
        omega
      have hWtop : W=M ∨ W+1=M := by
        by_contra! h
        have hm : W+1<M := by omega
        have hh := (hcov' (W+1)).mpr (by omega)
        have hmem : W+1 ∈ v := by simpa [show W+1 ≠ M by omega] using hh
        have := hWmax _ hmem
        omega
      have hvc : Covers q v := by
        intro a
        constructor
        · intro ha
          have := hWmax a ha
          simp [q,hV0]
          omega
        · intro ha
          have hh : a ≤ W := by simp [q,hV0] at ha; omega
          by_cases hae : a = W
          · simpa [hae] using hW
          · have hmem := (hcov' a).mpr (by omega)
            simpa [show a ≠ M by omega] using hmem
      let t := decide (W ≠ M)
      have htop : top 0 q false t = M := by
        unfold top offset Bool.valNat t
        simp only [Nat.zero_sub, Bool.false_eq_true, ite_false, Nat.sub_zero, zero_add,
          show q ≠ 0 by omega]
        rcases hWtop with h | h
        · simp [q,hV0,h]
        · have hn : W ≠ M := by omega
          simp [q,hV0,hn]
          omega
      refine ⟨[],v,0,q,false,t,by simp [Covers],hvc,hau,hav,?_,by rw [htop],?_⟩
      · simp [validFlags,show q ≠ 0 by omega]
      · rw [htop]
        simpa [offset,Bool.valNat] using he
    · have hufin : u.toFinset.Nonempty := by simpa using hunil
      let U := u.toFinset.max' hufin
      have hU : U ∈ u := by simpa [U] using Finset.max'_mem u.toFinset hufin
      have hUmax : ∀ x ∈ u, x ≤ U := fun x hx => Finset.le_max' _ _ (by simpa using hx)
      have hUM := hpre U hU
      obtain ⟨huc,hvc,hVcases,hWcases⟩ :=
        interval_split hcov' hpre hpost hsep hU hUmax hV hVmin hW hWmax
      let p := U+1
      let g := decide (V=U)
      let t := decide (W≠M)
      have hoff : offset p g = V := by
        unfold offset Bool.valNat p g
        rcases hVcases with h | h <;> simp [h]
      have htop : top p q g t = M := by
        unfold top Bool.valNat t
        rw [if_neg (show q ≠ 0 by omega), hoff]
        rcases hWcases with h | h
        · simp [h,q]
          omega
        · have hn : W ≠ M := by omega
          simp [q,hn]
          omega
      have hflags : validFlags p q g t := by
        refine ⟨by omega,by simp [p],?_⟩
        intro h
        have heV : V=U := of_decide_eq_true h
        by_cases hWM' : W=M
        · right
          simp [q,heV,hWM']
          omega
        · left
          simp [t,hWM']
      obtain ⟨hvc',hvmap⟩ := map_sub_interval hVW hvc
      let v' := v.map (·-V)
      have hav' : Avoid v' := unshift_avoid (show Avoid (v'.map (V+·)) from hvmap.symm ▸ hav)
      refine ⟨u,v',p,q,g,t,huc,hvc',hau,hav',hflags,by rw [htop],?_⟩
      rw [htop,hoff,hvmap]
      exact he

end CayleySplit
