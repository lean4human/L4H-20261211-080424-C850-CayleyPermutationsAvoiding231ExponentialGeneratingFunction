import CayleyDecompose

namespace CayleySplit

abbrev Code (n : ℕ) :=
  Σ i : Fin (n+1), Σ u : Word i.val, Σ v : Word (n-i.val),
    {b : Bool × Bool // validFlags u.val.1 v.val.1 b.1 b.2}

def mergeCode {n : ℕ} (c : Code n) : Word (n+1) := by
  rcases c with ⟨i,u,v,⟨⟨g,t⟩,hflags⟩⟩
  let M := top u.val.1 v.val.1 g t
  let w := u.val.2 ++ M :: v.val.2.map (offset u.val.1 g+·)
  have h := merge_cover_avoid u.2.2.1 v.2.2.1 u.2.2.2 v.2.2.2 g t hflags
  refine ⟨(M+1,w),?_,h.1,h.2.1⟩
  dsimp [w]
  simp only [List.length_append,List.length_cons,List.length_map,u.2.1,v.2.1]
  omega

theorem mergeCode_injective {n : ℕ} : Function.Injective (@mergeCode n) := by
  rintro ⟨i,u,v,⟨⟨g,t⟩,hflags⟩⟩ ⟨i',u',v',⟨⟨g',t'⟩,hflags'⟩⟩ h
  have he := congrArg (fun w : Word (n+1) => w.val.2) h
  have hh := unmerge_unique u.2.2.1 v.2.2.1 u.2.2.2 v.2.2.2
    u'.2.2.1 v'.2.2.1 u'.2.2.2 v'.2.2.2 hflags hflags' he
  obtain ⟨hu,hv,hp,hq,hg,ht⟩ := hh
  have hi : i=i' := by
    apply Fin.ext
    rw [← u.2.1, ← u'.2.1, hu]
  subst i'
  have huu : u=u' := Subtype.ext (Prod.ext hp hu)
  have hvv : v=v' := Subtype.ext (Prod.ext hq hv)
  subst u'
  subst v'
  change g=g' at hg
  change t=t' at ht
  subst g'
  subst t'
  rfl

theorem mergeCode_surjective {n : ℕ} : Function.Surjective (@mergeCode n) := by
  intro w
  have hk : 0 < w.val.1 := by
    by_contra! h
    have hzero : w.val.1=0 := by omega
    have hnil := covers_zero (hzero ▸ w.2.2.1)
    have hlen := w.2.1
    rw [hnil] at hlen
    simp at hlen
  obtain ⟨u,v,p,q,g,t,hu,hv,hau,hav,hflags,hkM,he⟩ :=
    unmerge_raw_exists hk w.2.2.1 w.2.2.2
  have hlength := congrArg List.length he
  rw [w.2.1,List.length_append,List.length_cons,List.length_map] at hlength
  let i : Fin (n+1) := ⟨u.length,by omega⟩
  let uc : Word i.val := ⟨(p,u),rfl,hu,hau⟩
  let vc : Word (n-i.val) := ⟨(q,v),by dsimp [i]; omega,hv,hav⟩
  refine ⟨⟨i,uc,vc,⟨(g,t),hflags⟩⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hkM.symm
  · exact he.symm

noncomputable def codeEquiv (n : ℕ) : Code n ≃ Word (n+1) :=
  Equiv.ofBijective mergeCode ⟨mergeCode_injective,mergeCode_surjective⟩

theorem code_card (n : ℕ) : Nat.card (Word (n+1)) = Nat.card (Code n) :=
  Nat.card_congr (codeEquiv n).symm

end CayleySplit
