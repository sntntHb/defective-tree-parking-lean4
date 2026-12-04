/-!
# Defective Parking Functions on Random Trees and Mappings (FORM-21022)

Standalone pure Lean 4 formalization (zero external imports, zero custom axioms)
resolving Open Problem (5) of Lackner and Panholzer (2016), surveyed in
arXiv:2505.15826 (Section 3, Open Problem (5)).
-/

namespace DefectiveTreeParking

/-! ## Section 1: Basic Finite-Type & List Utilities -/

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

@[simp] theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

@[simp] theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumList (l₁ ++ l₂) f = sumList l₁ f + sumList l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons]
    have hx : f x = g x := h x List.mem_cons_self
    have hxs : sumList xs f = sumList xs g := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [hx, hxs]

theorem sumList_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumList_cons, ih, Nat.mul_add]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumList_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
      sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList_nil]
    symm
    have h0 : sumList l₂ (fun _ => 0) = 0 := by
      rw [sumList_const]
      simp
    exact h0
  | cons a as ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem nodup_append_singleton {α : Type} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at hl ⊢
    rcases hl with ⟨hx, hxs⟩
    have hxa : a ≠ x := fun h => ha (by subst h; exact List.mem_cons_self)
    have ha_xs : a ∉ xs := fun h => ha (List.mem_cons_of_mem x h)
    refine ⟨?_, ih hxs ha_xs⟩
    intro hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    cases hmem with
    | inl h => exact hx h
    | inr h => exact hxa h.symm

def finListAux : (n k : Nat) → k ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, k + 1, hk =>
    finListAux n k (Nat.le_trans (Nat.le_succ k) hk) ++ [⟨k, hk⟩]

def finList (n : Nat) : List (Fin n) :=
  finListAux n n (Nat.le_refl n)

theorem mem_finListAux {n k : Nat} (hk : k ≤ n) (x : Fin n) :
    x ∈ finListAux n k hk ↔ x.val < k := by
  induction k with
  | zero =>
    simp [finListAux]
  | succ k ih =>
    simp only [finListAux, List.mem_append, List.mem_singleton]
    have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
    rw [ih hk']
    constructor
    · intro h
      cases h with
      | inl hlt => omega
      | inr heq =>
        have hv : x.val = k := congrArg Fin.val heq
        omega
    · intro hlt
      by_cases heq : x.val = k
      · right
        exact Fin.ext heq
      · left
        omega

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  rw [finList, mem_finListAux]
  exact x.isLt

theorem length_finListAux (n k : Nat) (hk : k ≤ n) :
    (finListAux n k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [finListAux, List.length_append, ih]

theorem length_finList (n : Nat) : (finList n).length = n :=
  length_finListAux n n (Nat.le_refl n)

theorem nodup_finListAux (n k : Nat) (hk : k ≤ n) :
    (finListAux n k hk).Nodup := by
  induction k with
  | zero => simp [finListAux]
  | succ k ih =>
    simp only [finListAux]
    have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
    apply nodup_append_singleton (ih hk')
    rw [mem_finListAux hk']
    change ¬(k < k)
    omega

theorem nodup_finList (n : Nat) : (finList n).Nodup :=
  nodup_finListAux n n (Nat.le_refl n)

def countTrue {n : Nat} (p : Fin n → Bool) : Nat :=
  sumList (finList n) (fun x => if p x then 1 else 0)

def updateBool {n : Nat} (p : Fin n → Bool) (v : Fin n) (b : Bool) : Fin n → Bool :=
  fun x => if x = v then b else p x

theorem sumList_update_add {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (v : α) (hv : v ∈ l) (f g : α → Nat)
    (hother : ∀ x ∈ l, x ≠ v → g x = f x) :
    sumList l g + f v = sumList l f + g v := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_nmem, hxs_nd⟩
    simp only [sumList_cons]
    by_cases hxv : x = v
    · subst hxv
      have hxs_eq : sumList xs g = sumList xs f := by
        apply sumList_congr
        intro y hy
        apply hother y (List.mem_cons_of_mem x hy)
        intro hyx
        subst hyx
        exact hx_nmem hy
      rw [hxs_eq]
      omega
    · have hv_xs : v ∈ xs := by
        simp only [List.mem_cons] at hv
        cases hv with
        | inl h => exact absurd h.symm hxv
        | inr h => exact h
      have hxg : g x = f x := hother x List.mem_cons_self hxv
      have ih_res := ih hxs_nd hv_xs (fun y hy hne => hother y (List.mem_cons_of_mem x hy) hne)
      rw [hxg]
      omega

theorem countTrue_update_true {n : Nat} (p : Fin n → Bool) (v : Fin n) (hv : p v = false) :
    countTrue (updateBool p v true) = countTrue p + 1 := by
  have h := sumList_update_add (finList n) (nodup_finList n) v (mem_finList v)
    (fun x => if p x then 1 else 0)
    (fun x => if updateBool p v true x then 1 else 0)
    (fun x _ hne => by simp [updateBool, hne])
  simp only [updateBool, ite_true, hv] at h
  change countTrue (updateBool p v true) + 0 = countTrue p + 1 at h
  omega

/-! ## Section 2: Defective Parking Semantics & Abelian Invariance -/

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterate f k (f x)

theorem iterate_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterate f (k + 1) x = f (iterate f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterate]
    exact ih (f x)

theorem iterate_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterate f (a + b) x = iterate f a (iterate f b x) := by
  induction a generalizing x with
  | zero => simp [iterate]
  | succ a ih =>
    rw [Nat.succ_add, iterate_succ, iterate_succ, ih]

theorem strong_nat_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  intro n
  have haux : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact h 0 (fun j hj => by omega)
    | succ k ih =>
      intro m hm
      exact h m (fun j hj => ih j (by omega))
  exact haux n n (Nat.le_refl n)

def walkStep {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (cur : Fin n) (fuel disp : Nat) : Option (Fin n × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if occ cur then
      walkStep f occ (f cur) fuel' (disp + 1)
    else
      some (cur, disp)

def parkSpot {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (x : Fin n) :
    Option (Fin n × Nat) :=
  walkStep f occ x n 0

def parkOcc {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (x : Fin n) :
    Fin n → Bool :=
  match parkSpot f occ x with
  | some (v, _) => updateBool occ v true
  | none => occ

@[simp] theorem parkOcc_of_none {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (x : Fin n)
    (h : parkSpot f occ x = none) : parkOcc f occ x = occ := by
  simp [parkOcc, h]

@[simp] theorem parkOcc_of_some {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (x : Fin n)
    {v : Fin n} {d : Nat} (h : parkSpot f occ x = some (v, d)) :
    parkOcc f occ x = updateBool occ v true := by
  simp [parkOcc, h]

def parkSeqAux {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    List (Fin n) → List (Option (Fin n × Nat)) × (Fin n → Bool)
  | [] => ([], occ)
  | x :: xs =>
    let res := parkSpot f occ x
    let occ' := match res with
      | some (v, _) => updateBool occ v true
      | none => occ
    let (rest, occEnd) := parkSeqAux f occ' xs
    (res :: rest, occEnd)

def parkSeq {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) :
    List (Option (Fin n × Nat)) × (Fin n → Bool) :=
  parkSeqAux f (fun _ => false) s

def traj {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) : List (Option (Fin n × Nat)) :=
  (parkSeq f s).1

def finalOcc {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) : Fin n → Bool :=
  (parkSeq f s).2

def countNone {n : Nat} : List (Option (Fin n × Nat)) → Nat
  | [] => 0
  | none :: xs => countNone xs + 1
  | some _ :: xs => countNone xs

def sumDisp {n : Nat} : List (Option (Fin n × Nat)) → Nat
  | [] => 0
  | none :: xs => sumDisp xs
  | some (_, d) :: xs => d + sumDisp xs

def defect {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) : Nat :=
  countNone (traj f s)

def totalDisp {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) : Nat :=
  sumDisp (traj f s)

theorem fin_pigeonhole {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∃ a b : Fin (n + 1), a.val < b.val ∧ g a = g b := by
  induction n with
  | zero =>
    exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | succ n ih =>
    by_cases hhit : ∃ i j : Fin (n + 2), i.val < j.val ∧ g i = g j
    · exact hhit
    · exfalso
      have hinj : ∀ a b : Fin (n + 2), g a = g b → a = b := by
        intro a b hab
        by_cases hlt : a.val < b.val
        · exact absurd ⟨a, b, hlt, hab⟩ hhit
        · by_cases hgt : b.val < a.val
          · exact absurd ⟨b, a, hgt, hab.symm⟩ hhit
          · exact Fin.ext (by omega)
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let v0 := g last
      have hne_v0 : ∀ a : Fin (n + 1), g ⟨a.val, by omega⟩ ≠ v0 := by
        intro a ha
        have heq := hinj ⟨a.val, by omega⟩ last ha
        have hv : (⟨a.val, by omega⟩ : Fin (n + 2)).val = last.val := congrArg Fin.val heq
        change a.val = n + 1 at hv
        omega
      let g' : Fin (n + 1) → Fin n := fun a =>
        let ga := g ⟨a.val, by omega⟩
        if hlt : ga.val < v0.val then
          ⟨ga.val, by omega⟩
        else
          ⟨ga.val - 1, by
            have hne : ga ≠ v0 := hne_v0 a
            have hne_v : ga.val ≠ v0.val := fun h => hne (Fin.ext h)
            omega⟩
      obtain ⟨a, b, hab_lt, hab_eq⟩ := ih g'
      have hga_ne : g ⟨a.val, by omega⟩ ≠ v0 := hne_v0 a
      have hgb_ne : g ⟨b.val, by omega⟩ ≠ v0 := hne_v0 b
      have hga_ne_val : (g ⟨a.val, by omega⟩).val ≠ v0.val := fun h => hga_ne (Fin.ext h)
      have hgb_ne_val : (g ⟨b.val, by omega⟩).val ≠ v0.val := fun h => hgb_ne (Fin.ext h)
      have hval_eq : (g' a).val = (g' b).val := congrArg Fin.val hab_eq
      have hga_eq : g ⟨a.val, by omega⟩ = g ⟨b.val, by omega⟩ := by
        dsimp [g'] at hval_eq
        split at hval_eq <;> split at hval_eq <;> simp only at hval_eq
        · exact Fin.ext hval_eq
        · omega
        · omega
        · exact Fin.ext (by omega)
      have heq := hinj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hga_eq
      have hv : (⟨a.val, by omega⟩ : Fin (n + 2)).val = (⟨b.val, by omega⟩ : Fin (n + 2)).val :=
        congrArg Fin.val heq
      change a.val = b.val at hv
      omega

theorem walkStep_spec {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (x : Fin n) (fuel disp : Nat) :
    (∀ v d, walkStep f occ x fuel disp = some (v, d) →
      ∃ k, k < fuel ∧ d = disp + k ∧ v = iterate f k x ∧
        occ (iterate f k x) = false ∧ (∀ j, j < k → occ (iterate f j x) = true)) ∧
    (walkStep f occ x fuel disp = none →
      ∀ k, k < fuel → occ (iterate f k x) = true) := by
  induction fuel generalizing x disp with
  | zero =>
    constructor
    · intro v d h; simp [walkStep] at h
    · intro _ k hk; omega
  | succ fuel ih =>
    simp only [walkStep]
    by_cases hocc : occ x = true
    · simp only [hocc, ite_true]
      obtain ⟨ih_some, ih_none⟩ := ih (f x) (disp + 1)
      constructor
      · intro v d h
        obtain ⟨k, hk, hd, hv, hfalse, hprev⟩ := ih_some v d h
        refine ⟨k + 1, by omega, by omega, ?_, ?_, ?_⟩
        · simpa [iterate] using hv
        · simpa [iterate] using hfalse
        · intro j hj
          cases j with
          | zero => simpa [iterate] using hocc
          | succ j' =>
            simpa [iterate] using hprev j' (by omega)
      · intro hnone k hk
        cases k with
        | zero => simpa [iterate] using hocc
        | succ k' =>
          simpa [iterate] using ih_none hnone k' (by omega)
    · have hfalse : occ x = false := Bool.eq_false_iff.mpr hocc
      simp only [hfalse]
      constructor
      · intro v d h
        injection h with h1
        have hv : x = v := congrArg Prod.fst h1
        have hd : disp = d := congrArg Prod.snd h1
        refine ⟨0, Nat.zero_lt_succ fuel, hd.symm, hv.symm, hfalse, fun j hj => by omega⟩
      · intro h; simp at h

theorem walkStep_some_of_mem {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (x : Fin n) (fuel disp k : Nat) (hk : k < fuel)
    (hfalse : occ (iterate f k x) = false)
    (hprev : ∀ j, j < k → occ (iterate f j x) = true) :
    walkStep f occ x fuel disp = some (iterate f k x, disp + k) := by
  induction k generalizing x disp fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [iterate] at hfalse ⊢
      simp [walkStep, hfalse]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hx : occ x = true := hprev 0 (Nat.zero_lt_succ k)
      simp only [walkStep, hx, ite_true]
      have hprev' : ∀ j, j < k → occ (iterate f j (f x)) = true := by
        intro j hj
        exact hprev (j + 1) (by omega)
      have hfalse' : occ (iterate f k (f x)) = false := by
        simpa [iterate] using hfalse
      have hih := ih (f x) fuel' (disp + 1) (by omega) hfalse' hprev'
      rw [hih]
      simp only [iterate]
      exact congrArg (fun d => some (iterate f k (f x), d)) (by omega)

theorem walkStep_none_all_occ {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (x : Fin n) (hnone : parkSpot f occ x = none) :
    ∀ k : Nat, occ (iterate f k x) = true := by
  have hlt : ∀ k < n, occ (iterate f k x) = true :=
    (walkStep_spec f occ x n 0).2 hnone
  apply strong_nat_ind
  intro k ih
  by_cases hkn : k < n
  · exact hlt k hkn
  · obtain ⟨a, b, hab_lt, hab_eq⟩ := fin_pigeonhole (fun i : Fin (n + 1) => iterate f i.val x)
    have hkm_lt : k - (b.val - a.val) < k := by omega
    have hk_split : k = (k - b.val) + b.val := by omega
    have hk_split2 : k - (b.val - a.val) = (k - b.val) + a.val := by omega
    have heq_iter : iterate f k x = iterate f (k - (b.val - a.val)) x := by
      calc iterate f k x
        _ = iterate f ((k - b.val) + b.val) x := by rw [← hk_split]
        _ = iterate f (k - b.val) (iterate f b.val x) := iterate_add f (k - b.val) b.val x
        _ = iterate f (k - b.val) (iterate f a.val x) := by rw [hab_eq]
        _ = iterate f ((k - b.val) + a.val) x := (iterate_add f (k - b.val) a.val x).symm
        _ = iterate f (k - (b.val - a.val)) x := by rw [← hk_split2]
    rw [heq_iter]
    exact ih _ hkm_lt

theorem parkOcc_comm {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (x y : Fin n) :
    parkOcc f (parkOcc f occ y) x = parkOcc f (parkOcc f occ x) y := by
  cases hx : parkSpot f occ x with
  | none =>
    have hx_all : ∀ k, occ (iterate f k x) = true := walkStep_none_all_occ f occ x hx
    cases hy : parkSpot f occ y with
    | none =>
      rw [parkOcc_of_none f occ y hy, parkOcc_of_none f occ x hx, parkOcc_of_none f occ y hy]
    | some vy =>
      rcases vy with ⟨v, dv⟩
      rw [parkOcc_of_some f occ y hy, parkOcc_of_none f occ x hx]
      have hx_none' : parkSpot f (updateBool occ v true) x = none := by
        cases hx' : parkSpot f (updateBool occ v true) x with
        | none => rfl
        | some ux =>
          rcases ux with ⟨u, du⟩
          obtain ⟨k, _, _, _, hfalse, _⟩ := (walkStep_spec f (updateBool occ v true) x n 0).1 u du hx'
          have hocc_k := hx_all k
          dsimp [updateBool] at hfalse
          split at hfalse
          · contradiction
          · rw [hocc_k] at hfalse; contradiction
      rw [parkOcc_of_none f (updateBool occ v true) x hx_none', parkOcc_of_some f occ y hy]
  | some ux =>
    rcases ux with ⟨u, du⟩
    obtain ⟨ku, hku_lt, hdu_eq, hu_eq, hu_false, hu_prev⟩ := (walkStep_spec f occ x n 0).1 u du hx
    cases hy : parkSpot f occ y with
    | none =>
      have hy_all : ∀ k, occ (iterate f k y) = true := walkStep_none_all_occ f occ y hy
      rw [parkOcc_of_none f occ y hy, parkOcc_of_some f occ x hx]
      have hy_none' : parkSpot f (updateBool occ u true) y = none := by
        cases hy' : parkSpot f (updateBool occ u true) y with
        | none => rfl
        | some vy =>
          rcases vy with ⟨v, dv⟩
          obtain ⟨k, _, _, _, hfalse, _⟩ := (walkStep_spec f (updateBool occ u true) y n 0).1 v dv hy'
          have hocc_k := hy_all k
          dsimp [updateBool] at hfalse
          split at hfalse
          · contradiction
          · rw [hocc_k] at hfalse; contradiction
      rw [parkOcc_of_none f (updateBool occ u true) y hy_none']
    | some vy =>
      rcases vy with ⟨v, dv⟩
      obtain ⟨kv, hkv_lt, hdv_eq, hv_eq, hv_false, hv_prev⟩ := (walkStep_spec f occ y n 0).1 v dv hy
      by_cases huv : u = v
      · subst huv
        let occ' := updateBool occ u true
        have hspot_eq : Option.map Prod.fst (parkSpot f occ' x) =
            Option.map Prod.fst (parkSpot f occ' y) := by
          cases hw : parkSpot f occ' u with
          | none =>
            have hu_all : ∀ k, occ' (iterate f k u) = true := walkStep_none_all_occ f occ' u hw
            have hx_all : ∀ k, occ' (iterate f k x) = true := by
              intro k
              by_cases hlt : k < ku
              · have := hu_prev k hlt
                dsimp [occ', updateBool]
                split <;> simp [this]
              · have hk_sp : k = (k - ku) + ku := by omega
                have hk_eq : iterate f k x = iterate f (k - ku) u := by
                  calc iterate f k x
                    _ = iterate f ((k - ku) + ku) x := by rw [← hk_sp]
                    _ = iterate f (k - ku) (iterate f ku x) := iterate_add f (k - ku) ku x
                    _ = iterate f (k - ku) u := by rw [← hu_eq]
                rw [hk_eq]
                exact hu_all (k - ku)
            have hy_all : ∀ k, occ' (iterate f k y) = true := by
              intro k
              by_cases hlt : k < kv
              · have := hv_prev k hlt
                dsimp [occ', updateBool]
                split <;> simp [this]
              · have hk_sp : k = (k - kv) + kv := by omega
                have hk_eq : iterate f k y = iterate f (k - kv) u := by
                  calc iterate f k y
                    _ = iterate f ((k - kv) + kv) y := by rw [← hk_sp]
                    _ = iterate f (k - kv) (iterate f kv y) := iterate_add f (k - kv) kv y
                    _ = iterate f (k - kv) u := by rw [← hv_eq]
                rw [hk_eq]
                exact hu_all (k - kv)
            have hx_none : parkSpot f occ' x = none := by
              cases hx' : parkSpot f occ' x with
              | none => rfl
              | some p =>
                obtain ⟨k, _, _, _, hf, _⟩ := (walkStep_spec f occ' x n 0).1 p.1 p.2 hx'
                rw [hx_all k] at hf; contradiction
            have hy_none : parkSpot f occ' y = none := by
              cases hy' : parkSpot f occ' y with
              | none => rfl
              | some p =>
                obtain ⟨k, _, _, _, hf, _⟩ := (walkStep_spec f occ' y n 0).1 p.1 p.2 hy'
                rw [hy_all k] at hf; contradiction
            rw [hx_none, hy_none]
          | some wd =>
            rcases wd with ⟨w, dw⟩
            obtain ⟨kw, hkw_lt, _, hw_eq, hw_false, hw_prev⟩ := (walkStep_spec f occ' u n 0).1 w dw hw
            have hmin_bound : ∀ z : Fin n, (∃ m, occ' (iterate f m z) = false) →
                ∃ m0 < n, occ' (iterate f m0 z) = false ∧ ∀ j < m0, occ' (iterate f j z) = true := by
              intro z ⟨m, hm⟩
              have hex : ∃ m0, occ' (iterate f m0 z) = false ∧ ∀ j < m0, occ' (iterate f j z) = true := by
                revert hm
                refine strong_nat_ind (P := fun m => occ' (iterate f m z) = false →
                  ∃ m0, occ' (iterate f m0 z) = false ∧ ∀ j < m0, occ' (iterate f j z) = true) ?_ m
                intro m ihm hm
                by_cases hprev : ∀ j < m, occ' (iterate f j z) = true
                · exact ⟨m, hm, hprev⟩
                · have hexj : ∃ j, j < m ∧ occ' (iterate f j z) = false := by
                    clear ihm hm
                    induction m with
                    | zero => exfalso; apply hprev; intro j hj; omega
                    | succ m' ihj =>
                      by_cases hm' : occ' (iterate f m' z) = false
                      · exact ⟨m', Nat.lt_succ_self m', hm'⟩
                      · have hm'_t : occ' (iterate f m' z) = true := by
                          cases hc : occ' (iterate f m' z) <;> simp_all
                        have hprev' : ¬ ∀ j < m', occ' (iterate f j z) = true := by
                          intro h
                          apply hprev
                          intro j hj
                          by_cases hjm : j = m'
                          · subst hjm; exact hm'_t
                          · exact h j (by omega)
                        obtain ⟨j, hj, hfj⟩ := ihj hprev'
                        exact ⟨j, by omega, hfj⟩
                  obtain ⟨j, hj_lt, hj_f⟩ := hexj
                  exact ihm j hj_lt hj_f
              obtain ⟨m0, hm0_f, hm0_prev⟩ := hex
              by_cases hm0_lt : m0 < n
              · exact ⟨m0, hm0_lt, hm0_f, hm0_prev⟩
              · exfalso
                obtain ⟨a, b, hab_lt, hab_eq⟩ := fin_pigeonhole (fun i : Fin (n + 1) => iterate f i.val z)
                have s1 : m0 = (m0 - b.val) + b.val := by omega
                have s2 : m0 - (b.val - a.val) = (m0 - b.val) + a.val := by omega
                have heq_iter : iterate f m0 z = iterate f (m0 - (b.val - a.val)) z := by
                  calc iterate f m0 z
                    _ = iterate f ((m0 - b.val) + b.val) z := by rw [← s1]
                    _ = iterate f (m0 - b.val) (iterate f b.val z) := iterate_add f (m0 - b.val) b.val z
                    _ = iterate f (m0 - b.val) (iterate f a.val z) := by rw [hab_eq]
                    _ = iterate f ((m0 - b.val) + a.val) z := (iterate_add f (m0 - b.val) a.val z).symm
                    _ = iterate f (m0 - (b.val - a.val)) z := by rw [← s2]
                have hlt' : m0 - (b.val - a.val) < m0 := by omega
                have htrue := hm0_prev _ hlt'
                rw [← heq_iter, hm0_f] at htrue
                contradiction
            have hx_has : ∃ m, occ' (iterate f m x) = false := by
              refine ⟨kw + ku, ?_⟩
              rw [iterate_add, ← hu_eq]
              exact hw_false
            have hy_has : ∃ m, occ' (iterate f m y) = false := by
              refine ⟨kw + kv, ?_⟩
              rw [iterate_add, ← hv_eq]
              exact hw_false
            obtain ⟨mx, hmx_lt, hmx_f, hmx_prev⟩ := hmin_bound x hx_has
            obtain ⟨my, hmy_lt, hmy_f, hmy_prev⟩ := hmin_bound y hy_has
            have hmx_eq : mx = kw + ku := by
              have hge : mx ≥ ku := by
                by_cases hlt : mx < ku
                · exfalso
                  have h1 := hu_prev mx hlt
                  dsimp [occ', updateBool] at hmx_f
                  split at hmx_f
                  · contradiction
                  · rw [h1] at hmx_f; contradiction
                · omega
              have s : mx = (mx - ku) + ku := by omega
              have heq1 : iterate f mx x = iterate f (mx - ku) u := by
                calc iterate f mx x
                  _ = iterate f ((mx - ku) + ku) x := by rw [← s]
                  _ = iterate f (mx - ku) (iterate f ku x) := iterate_add f (mx - ku) ku x
                  _ = iterate f (mx - ku) u := by rw [← hu_eq]
              have hge2 : mx - ku ≥ kw := by
                by_cases hlt : mx - ku < kw
                · exfalso
                  have h1 := hw_prev (mx - ku) hlt
                  rw [← heq1, hmx_f] at h1
                  contradiction
                · omega
              have hle : mx ≤ kw + ku := by
                by_cases hgt : mx > kw + ku
                · exfalso
                  have h1 := hmx_prev (kw + ku) hgt
                  rw [iterate_add, ← hu_eq, hw_false] at h1
                  contradiction
                · omega
              omega
            have hmy_eq : my = kw + kv := by
              have hge : my ≥ kv := by
                by_cases hlt : my < kv
                · exfalso
                  have h1 := hv_prev my hlt
                  dsimp [occ', updateBool] at hmy_f
                  split at hmy_f
                  · contradiction
                  · rw [h1] at hmy_f; contradiction
                · omega
              have s : my = (my - kv) + kv := by omega
              have heq1 : iterate f my y = iterate f (my - kv) u := by
                calc iterate f my y
                  _ = iterate f ((my - kv) + kv) y := by rw [← s]
                  _ = iterate f (my - kv) (iterate f kv y) := iterate_add f (my - kv) kv y
                  _ = iterate f (my - kv) u := by rw [← hv_eq]
              have hge2 : my - kv ≥ kw := by
                by_cases hlt : my - kv < kw
                · exfalso
                  have h1 := hw_prev (my - kv) hlt
                  rw [← heq1, hmy_f] at h1
                  contradiction
                · omega
              have hle : my ≤ kw + kv := by
                by_cases hgt : my > kw + kv
                · exfalso
                  have h1 := hmy_prev (kw + kv) hgt
                  rw [iterate_add, ← hv_eq, hw_false] at h1
                  contradiction
                · omega
              omega
            have hpx : parkSpot f occ' x = some (w, mx) := by
              unfold parkSpot
              have hres := walkStep_some_of_mem f occ' x n 0 mx hmx_lt hmx_f hmx_prev
              rw [hmx_eq, iterate_add, ← hu_eq, ← hw_eq] at hres
              simpa [hmx_eq] using hres
            have hpy : parkSpot f occ' y = some (w, my) := by
              unfold parkSpot
              have hres := walkStep_some_of_mem f occ' y n 0 my hmy_lt hmy_f hmy_prev
              rw [hmy_eq, iterate_add, ← hv_eq, ← hw_eq] at hres
              simpa [hmy_eq] using hres
            rw [hpx, hpy]
            rfl
        rw [parkOcc_of_some f occ y hy, parkOcc_of_some f occ x hx]
        change parkOcc f occ' x = parkOcc f occ' y
        cases hpx : parkSpot f occ' x with
        | none =>
          have hpy : parkSpot f occ' y = none := by
            cases hpy' : parkSpot f occ' y with
            | none => rfl
            | some p => simp [hpx, hpy'] at hspot_eq
          rw [parkOcc_of_none f occ' x hpx, parkOcc_of_none f occ' y hpy]
        | some px =>
          rcases px with ⟨wx, dx⟩
          have hpy : ∃ dy, parkSpot f occ' y = some (wx, dy) := by
            cases hpy' : parkSpot f occ' y with
            | none => simp [hpx, hpy'] at hspot_eq
            | some py =>
              rcases py with ⟨wy, dy⟩
              simp [hpx, hpy'] at hspot_eq
              subst hspot_eq
              exact ⟨dy, rfl⟩
          obtain ⟨dy, hpy⟩ := hpy
          rw [parkOcc_of_some f occ' x hpx, parkOcc_of_some f occ' y hpy]
      · have hvu : v ≠ u := fun h => huv h.symm
        have hx' : parkSpot f (updateBool occ v true) x = some (u, du) := by
          unfold parkSpot
          have hfu : updateBool occ v true (iterate f ku x) = false := by
            dsimp [updateBool]
            rw [← hu_eq]
            simp [huv]
            rw [hu_eq]
            exact hu_false
          have hpu : ∀ j, j < ku → updateBool occ v true (iterate f j x) = true := by
            intro j hj
            dsimp [updateBool]
            split
            · rfl
            · exact hu_prev j hj
          have hres := walkStep_some_of_mem f (updateBool occ v true) x n 0 ku hku_lt hfu hpu
          rw [← hu_eq, show 0 + ku = du by omega] at hres
          exact hres
        have hy' : parkSpot f (updateBool occ u true) y = some (v, dv) := by
          unfold parkSpot
          have hfv : updateBool occ u true (iterate f kv y) = false := by
            dsimp [updateBool]
            rw [← hv_eq]
            simp [hvu]
            rw [hv_eq]
            exact hv_false
          have hpv : ∀ j, j < kv → updateBool occ u true (iterate f j y) = true := by
            intro j hj
            dsimp [updateBool]
            split
            · rfl
            · exact hv_prev j hj
          have hres := walkStep_some_of_mem f (updateBool occ u true) y n 0 kv hkv_lt hfv hpv
          rw [← hv_eq, show 0 + kv = dv by omega] at hres
          exact hres
        rw [parkOcc_of_some f occ y hy, parkOcc_of_some f occ x hx]
        rw [parkOcc_of_some f (updateBool occ v true) x hx', parkOcc_of_some f (updateBool occ u true) y hy']
        funext z
        dsimp [updateBool]
        by_cases hzu : z = u <;> by_cases hzv : z = v
        · subst hzu; exact absurd hzv huv
        · simp [hzu]
        · simp [hzv]
        · simp [hzu, hzv]

theorem parkSeqAux_occ_eq {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (s : List (Fin n)) :
    (parkSeqAux f occ s).2 = s.foldl (parkOcc f) occ := by
  induction s generalizing occ with
  | nil => rfl
  | cons x xs ih =>
    simp only [parkSeqAux, List.foldl_cons]
    have ih' := ih (parkOcc f occ x)
    dsimp [parkOcc] at ih'
    exact ih'

theorem parkSeqAux_count {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) (s : List (Fin n)) :
    countNone (parkSeqAux f occ s).1 + countTrue (parkSeqAux f occ s).2 =
      s.length + countTrue occ := by
  induction s generalizing occ with
  | nil =>
    simp [parkSeqAux, countNone]
  | cons x xs ih =>
    simp only [parkSeqAux, List.length_cons]
    cases hres : parkSpot f occ x with
    | none =>
      have ih' := ih occ
      simp only [countNone] at ih' ⊢
      omega
    | some p =>
      rcases p with ⟨v, d⟩
      obtain ⟨k, _, _, hv_eq, hv_false, _⟩ := (walkStep_spec f occ x n 0).1 v d hres
      have hocc_v : occ v = false := by rw [hv_eq]; exact hv_false
      have ih' := ih (updateBool occ v true)
      rw [countTrue_update_true occ v hocc_v] at ih'
      simp only [countNone] at ih' ⊢
      omega

theorem defect_add_occupied {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) :
    defect f s + countTrue (finalOcc f s) = s.length := by
  have h := parkSeqAux_count f (fun _ => false) s
  have h0 : countTrue (fun _ : Fin n => false) = 0 := by
    unfold countTrue
    simp [sumList_const]
  rw [h0, Nat.add_zero] at h
  exact h

theorem foldl_parkOcc_perm {n : Nat} (f : Fin n → Fin n) {s₁ s₂ : List (Fin n)}
    (hp : List.Perm s₁ s₂) :
    ∀ occ, s₁.foldl (parkOcc f) occ = s₂.foldl (parkOcc f) occ := by
  induction hp with
  | nil => intro occ; rfl
  | cons x _ ih =>
    intro occ
    simp only [List.foldl_cons]
    exact ih (parkOcc f occ x)
  | swap x y l =>
    intro occ
    simp only [List.foldl_cons]
    rw [parkOcc_comm]
  | trans _ _ ih₁ ih₂ =>
    intro occ
    exact (ih₁ occ).trans (ih₂ occ)

theorem finalOcc_perm {n : Nat} (f : Fin n → Fin n) {s₁ s₂ : List (Fin n)}
    (hp : List.Perm s₁ s₂) :
    finalOcc f s₁ = finalOcc f s₂ := by
  unfold finalOcc parkSeq
  rw [parkSeqAux_occ_eq, parkSeqAux_occ_eq]
  exact foldl_parkOcc_perm f hp (fun _ => false)

theorem defect_perm {n : Nat} (f : Fin n → Fin n) {s₁ s₂ : List (Fin n)}
    (hp : List.Perm s₁ s₂) :
    defect f s₁ = defect f s₂ := by
  have h1 := defect_add_occupied f s₁
  have h2 := defect_add_occupied f s₂
  have hocc := finalOcc_perm f hp
  have hlen := hp.length_eq
  rw [hocc, hlen] at h1
  omega

/-! ## Section 3: Finite Function Sums and Moon's Weighted Tree Formula -/

def prodList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 1
  | x :: xs => f x * prodList xs f

@[simp] theorem prodList_nil {α : Type} (f : α → Nat) : prodList [] f = 1 := rfl

@[simp] theorem prodList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    prodList (x :: xs) f = f x * prodList xs f := rfl

theorem prodList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    prodList (l₁ ++ l₂) f = prodList l₁ f * prodList l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_assoc]

theorem prodList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : prodList l f = prodList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodList_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem prodList_const {α : Type} (l : List α) (c : Nat) :
    prodList l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [prodList_cons, List.length_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem prodList_mul {α : Type} (l : List α) (f g : α → Nat) :
    prodList l (fun x => f x * g x) = prodList l f * prodList l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [prodList_cons, ih]
    ac_rfl

def updateFun {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem updateFun_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    updateFun f a b a = b := by simp [updateFun]

@[simp] theorem updateFun_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β)
    (hne : x ≠ a) : updateFun f a b x = f x := by simp [updateFun, hne]

theorem updateFun_comm {α β : Type} [DecidableEq α] (f : α → β) {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (b₁ b₂ : β) : updateFun (updateFun f a₁ b₁) a₂ b₂ = updateFun (updateFun f a₂ b₂) a₁ b₁ := by
  funext x
  dsimp [updateFun]
  by_cases h1 : x = a₁ <;> by_cases h2 : x = a₂
  · subst h1; exact absurd h2 hne
  · subst h1; simp [hne]
  · subst h2; simp [hne.symm]
  · simp [h1, h2]

theorem updateFun_idem {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b₁ b₂ : β) :
    updateFun (updateFun f a b₁) a b₂ = updateFun f a b₂ := by
  funext x
  dsimp [updateFun]
  by_cases h : x = a <;> simp [h]

def sumMapsAux (m r : Nat) : (k : Nat) → k ≤ m → (Fin m → List (Fin r)) →
    (Fin m → Fin r) → ((Fin m → Fin r) → Nat) → Nat
  | 0, _, _, f, w => w f
  | k + 1, hk, allowed, f, w =>
    let i : Fin m := ⟨k, hk⟩
    sumList (allowed i) (fun v =>
      sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f i v) w)

def sumMapsGen (m r : Nat) (hr : 0 < r) (allowed : Fin m → List (Fin r))
    (w : (Fin m → Fin r) → Nat) : Nat :=
  sumMapsAux m r m (Nat.le_refl m) allowed (fun _ => ⟨0, hr⟩) w

theorem sumMapsAux_congr {m r : Nat} (k : Nat) (hk : k ≤ m) (allowed : Fin m → List (Fin r))
    (f : Fin m → Fin r) (w₁ w₂ : (Fin m → Fin r) → Nat)
    (h : ∀ g : Fin m → Fin r, (∀ j : Fin m, j.val < k → g j ∈ allowed j) →
      (∀ j : Fin m, k ≤ j.val → g j = f j) → w₁ g = w₂ g) :
    sumMapsAux m r k hk allowed f w₁ = sumMapsAux m r k hk allowed f w₂ := by
  induction k generalizing f with
  | zero =>
    apply h f
    · intro j hj; omega
    · intro j _; rfl
  | succ k ih =>
    simp only [sumMapsAux]
    apply sumList_congr
    intro v hv
    apply ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v)
    intro g hg_in hg_eq
    apply h g
    · intro j hj
      by_cases hjk : j.val = k
      · have heq : j = ⟨k, hk⟩ := Fin.ext hjk
        rw [heq]
        have heq2 : g ⟨k, hk⟩ = updateFun f ⟨k, hk⟩ v ⟨k, hk⟩ := hg_eq ⟨k, hk⟩ (Nat.le_refl k)
        simpa [heq2, updateFun_self] using hv
      · exact hg_in j (by omega)
    · intro j hj
      have hne : j ≠ ⟨k, hk⟩ := fun heq => by
        have hval := congrArg Fin.val heq
        change j.val = k at hval
        omega
      have h1 := hg_eq j (by omega)
      rw [h1]
      exact updateFun_ne f v hne

theorem sumMapsAux_allowed_congr {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed₁ allowed₂ : Fin m → List (Fin r)) (f : Fin m → Fin r) (w : (Fin m → Fin r) → Nat)
    (h : ∀ j : Fin m, j.val < k → allowed₁ j = allowed₂ j) :
    sumMapsAux m r k hk allowed₁ f w = sumMapsAux m r k hk allowed₂ f w := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumMapsAux]
    have hk_eq : allowed₁ ⟨k, hk⟩ = allowed₂ ⟨k, hk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [hk_eq]
    apply sumList_congr
    intro v _
    exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v)
      (fun j hj => h j (by omega))

theorem sumMapsGen_congr {m r : Nat} (hr : 0 < r) (allowed : Fin m → List (Fin r))
    (w₁ w₂ : (Fin m → Fin r) → Nat)
    (h : ∀ g : Fin m → Fin r, (∀ j : Fin m, g j ∈ allowed j) → w₁ g = w₂ g) :
    sumMapsGen m r hr allowed w₁ = sumMapsGen m r hr allowed w₂ := by
  apply sumMapsAux_congr
  intro g hg _
  exact h g (fun j => hg j j.isLt)

theorem sumMapsAux_add {m r : Nat} (k : Nat) (hk : k ≤ m) (allowed : Fin m → List (Fin r))
    (f : Fin m → Fin r) (w₁ w₂ : (Fin m → Fin r) → Nat) :
    sumMapsAux m r k hk allowed f (fun g => w₁ g + w₂ g) =
      sumMapsAux m r k hk allowed f w₁ + sumMapsAux m r k hk allowed f w₂ := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumMapsAux]
    rw [← sumList_add]
    apply sumList_congr
    intro v _
    exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v)

theorem sumMapsGen_add {m r : Nat} (hr : 0 < r) (allowed : Fin m → List (Fin r))
    (w₁ w₂ : (Fin m → Fin r) → Nat) :
    sumMapsGen m r hr allowed (fun g => w₁ g + w₂ g) =
      sumMapsGen m r hr allowed w₁ + sumMapsGen m r hr allowed w₂ :=
  sumMapsAux_add m (Nat.le_refl m) allowed _ w₁ w₂

theorem sumMapsAux_mul_left {m r : Nat} (c : Nat) (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r) (w : (Fin m → Fin r) → Nat) :
    sumMapsAux m r k hk allowed f (fun g => c * w g) =
      c * sumMapsAux m r k hk allowed f w := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumMapsAux]
    rw [← sumList_mul_left]
    apply sumList_congr
    intro v _
    exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v)

theorem sumMapsGen_mul_left {m r : Nat} (hr : 0 < r) (c : Nat) (allowed : Fin m → List (Fin r))
    (w : (Fin m → Fin r) → Nat) :
    sumMapsGen m r hr allowed (fun g => c * w g) = c * sumMapsGen m r hr allowed w :=
  sumMapsAux_mul_left c m (Nat.le_refl m) allowed _ w

theorem sumMapsAux_peel {m r : Nat} (k : Nat) (hk : k ≤ m) (allowed : Fin m → List (Fin r))
    (f : Fin m → Fin r) (j : Fin m) (hj : j.val < k) (w : (Fin m → Fin r) → Nat) :
    sumMapsAux m r k hk allowed f w =
      sumList (allowed j) (fun b => sumMapsAux m r k hk (updateFun allowed j [b]) f w) := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    simp only [sumMapsAux]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hjeq]
      simp only [updateFun_self]
      apply sumList_congr
      intro b _
      symm
      simp only [sumList_cons, sumList_nil, Nat.add_zero]
      apply sumMapsAux_allowed_congr
      intro i hi
      have hne : i ≠ ⟨k, hk⟩ := fun h => by
        have hv := congrArg Fin.val h
        change i.val = k at hv
        omega
      exact updateFun_ne allowed [b] hne
    · have hlt : j.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hjk (congrArg Fin.val h).symm
      simp only [updateFun_ne _ _ hne]
      have h1 : sumList (allowed ⟨k, hk⟩) (fun v =>
          sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v) w) =
          sumList (allowed ⟨k, hk⟩) (fun v =>
            sumList (allowed j) (fun b =>
              sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) (updateFun allowed j [b])
                (updateFun f ⟨k, hk⟩ v) w)) := by
        apply sumList_congr
        intro v _
        exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v) hlt
      rw [h1, sumList_comm]

theorem sumMapsGen_peel {m r : Nat} (hr : 0 < r) (allowed : Fin m → List (Fin r))
    (j : Fin m) (w : (Fin m → Fin r) → Nat) :
    sumMapsGen m r hr allowed w =
      sumList (allowed j) (fun b => sumMapsGen m r hr (updateFun allowed j [b]) w) :=
  sumMapsAux_peel m (Nat.le_refl m) allowed _ j j.isLt w

theorem sumList_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumList_cons, ih, Nat.add_mul]

theorem sumMapsAux_prod {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r) (g : Fin m → Fin r → Nat) :
    sumMapsAux m r k hk allowed f (fun h => prodList (finListAux m k hk) (fun i => g i (h i))) =
      prodList (finListAux m k hk) (fun i => sumList (allowed i) (fun v => g i v)) := by
  induction k generalizing f with
  | zero => simp [sumMapsAux, finListAux]
  | succ k ih =>
    simp only [sumMapsAux, finListAux, prodList_append, prodList_cons, prodList_nil, Nat.mul_one]
    have hcon : ∀ v ∈ allowed ⟨k, hk⟩,
        sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v)
          (fun h => prodList (finListAux m k (Nat.le_trans (Nat.le_succ k) hk)) (fun i => g i (h i)) * g ⟨k, hk⟩ (h ⟨k, hk⟩)) =
        g ⟨k, hk⟩ v * prodList (finListAux m k (Nat.le_trans (Nat.le_succ k) hk))
          (fun i => sumList (allowed i) (fun u => g i u)) := by
      intro v _
      have h1 : sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v)
          (fun h => prodList (finListAux m k (Nat.le_trans (Nat.le_succ k) hk)) (fun i => g i (h i)) * g ⟨k, hk⟩ (h ⟨k, hk⟩)) =
          sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v)
          (fun h => g ⟨k, hk⟩ v * prodList (finListAux m k (Nat.le_trans (Nat.le_succ k) hk)) (fun i => g i (h i))) := by
        apply sumMapsAux_congr
        intro h _ hh_eq
        have hk_eq := hh_eq ⟨k, hk⟩ (Nat.le_refl k)
        rw [hk_eq]
        simp [Nat.mul_comm]
      rw [h1, sumMapsAux_mul_left, ih]
    rw [sumList_congr _ _ _ hcon]
    rw [sumList_mul_right, Nat.mul_comm]

theorem sumMapsGen_prod {m r : Nat} (hr : 0 < r) (allowed : Fin m → List (Fin r))
    (g : Fin m → Fin r → Nat) :
    sumMapsGen m r hr allowed (fun h => prodList (finList m) (fun i => g i (h i))) =
      prodList (finList m) (fun i => sumList (allowed i) (fun v => g i v)) :=
  sumMapsAux_prod m (Nat.le_refl m) allowed _ g

theorem sumMapsAux_comm {m₁ r₁ m₂ r₂ : Nat}
    (k₁ : Nat) (hk₁ : k₁ ≤ m₁) (a₁ : Fin m₁ → List (Fin r₁)) (f₁ : Fin m₁ → Fin r₁)
    (k₂ : Nat) (hk₂ : k₂ ≤ m₂) (a₂ : Fin m₂ → List (Fin r₂)) (f₂ : Fin m₂ → Fin r₂)
    (w : (Fin m₁ → Fin r₁) → (Fin m₂ → Fin r₂) → Nat) :
    sumMapsAux m₁ r₁ k₁ hk₁ a₁ f₁ (fun g₁ => sumMapsAux m₂ r₂ k₂ hk₂ a₂ f₂ (fun g₂ => w g₁ g₂)) =
      sumMapsAux m₂ r₂ k₂ hk₂ a₂ f₂ (fun g₂ => sumMapsAux m₁ r₁ k₁ hk₁ a₁ f₁ (fun g₁ => w g₁ g₂)) := by
  induction k₁ generalizing f₁ with
  | zero =>
    simp only [sumMapsAux]
  | succ k₁ ih =>
    simp only [sumMapsAux]
    have h1 : sumList (a₁ ⟨k₁, hk₁⟩) (fun v =>
        sumMapsAux m₁ r₁ k₁ (Nat.le_trans (Nat.le_succ k₁) hk₁) a₁ (updateFun f₁ ⟨k₁, hk₁⟩ v)
          (fun g₁ => sumMapsAux m₂ r₂ k₂ hk₂ a₂ f₂ (fun g₂ => w g₁ g₂))) =
        sumList (a₁ ⟨k₁, hk₁⟩) (fun v =>
          sumMapsAux m₂ r₂ k₂ hk₂ a₂ f₂ (fun g₂ =>
            sumMapsAux m₁ r₁ k₁ (Nat.le_trans (Nat.le_succ k₁) hk₁) a₁ (updateFun f₁ ⟨k₁, hk₁⟩ v)
              (fun g₁ => w g₁ g₂))) := by
      apply sumList_congr
      intro v _
      exact ih (Nat.le_trans (Nat.le_succ k₁) hk₁) (updateFun f₁ ⟨k₁, hk₁⟩ v)
    rw [h1]
    clear ih h1
    induction k₂ generalizing f₂ with
    | zero => rfl
    | succ k₂ ih₂ =>
      simp only [sumMapsAux]
      have h2 : sumList (a₁ ⟨k₁, hk₁⟩) (fun v =>
          sumList (a₂ ⟨k₂, hk₂⟩) (fun u =>
            sumMapsAux m₂ r₂ k₂ (Nat.le_trans (Nat.le_succ k₂) hk₂) a₂ (updateFun f₂ ⟨k₂, hk₂⟩ u)
              (fun g₂ => sumMapsAux m₁ r₁ k₁ (Nat.le_trans (Nat.le_succ k₁) hk₁) a₁ (updateFun f₁ ⟨k₁, hk₁⟩ v)
                (fun g₁ => w g₁ g₂)))) =
          sumList (a₂ ⟨k₂, hk₂⟩) (fun u =>
            sumList (a₁ ⟨k₁, hk₁⟩) (fun v =>
              sumMapsAux m₂ r₂ k₂ (Nat.le_trans (Nat.le_succ k₂) hk₂) a₂ (updateFun f₂ ⟨k₂, hk₂⟩ u)
                (fun g₂ => sumMapsAux m₁ r₁ k₁ (Nat.le_trans (Nat.le_succ k₁) hk₁) a₁ (updateFun f₁ ⟨k₁, hk₁⟩ v)
                  (fun g₁ => w g₁ g₂)))) :=
        sumList_comm (a₁ ⟨k₁, hk₁⟩) (a₂ ⟨k₂, hk₂⟩) _
      rw [h2]
      apply sumList_congr
      intro u _
      exact ih₂ (Nat.le_trans (Nat.le_succ k₂) hk₂) (updateFun f₂ ⟨k₂, hk₂⟩ u)

theorem sumMapsGen_comm {m₁ r₁ m₂ r₂ : Nat} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a₁ : Fin m₁ → List (Fin r₁)) (a₂ : Fin m₂ → List (Fin r₂))
    (w : (Fin m₁ → Fin r₁) → (Fin m₂ → Fin r₂) → Nat) :
    sumMapsGen m₁ r₁ hr₁ a₁ (fun g₁ => sumMapsGen m₂ r₂ hr₂ a₂ (fun g₂ => w g₁ g₂)) =
      sumMapsGen m₂ r₂ hr₂ a₂ (fun g₂ => sumMapsGen m₁ r₁ hr₁ a₁ (fun g₁ => w g₁ g₂)) :=
  sumMapsAux_comm m₁ (Nat.le_refl m₁) a₁ _ m₂ (Nat.le_refl m₂) a₂ _ w

theorem sumMapsAux_update_ge {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r)
    (j : Fin m) (hj : k ≤ j.val) (b₁ b₂ : Fin r) (w : (Fin m → Fin r) → Nat) :
    sumMapsAux m r k hk allowed (updateFun f j b₁) (fun g => w (updateFun g j b₂)) =
      sumMapsAux m r k hk allowed (updateFun f j b₂) w := by
  induction k generalizing f with
  | zero =>
    simp only [sumMapsAux, updateFun_idem]
  | succ k ih =>
    simp only [sumMapsAux]
    apply sumList_congr
    intro v _
    have hne : j ≠ ⟨k, hk⟩ := fun h => by
      have hv := congrArg Fin.val h
      change j.val = k at hv
      omega
    rw [updateFun_comm f hne b₁ v, updateFun_comm f hne b₂ v]
    exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v) (by omega)

theorem sumMapsAux_replace_singleton {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r)
    (j : Fin m) (hj : j.val < k) (b₁ b₂ : Fin r) (w : (Fin m → Fin r) → Nat) :
    sumMapsAux m r k hk (updateFun allowed j [b₁]) f (fun g => w (updateFun g j b₂)) =
      sumMapsAux m r k hk (updateFun allowed j [b₂]) f w := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    simp only [sumMapsAux]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hjeq]
      simp only [updateFun_self, sumList_cons, sumList_nil, Nat.add_zero]
      have hallow : sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk)
          (updateFun allowed ⟨k, hk⟩ [b₁]) (updateFun f ⟨k, hk⟩ b₁)
          (fun g => w (updateFun g ⟨k, hk⟩ b₂)) =
          sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk)
          (updateFun allowed ⟨k, hk⟩ [b₂]) (updateFun f ⟨k, hk⟩ b₁)
          (fun g => w (updateFun g ⟨k, hk⟩ b₂)) := by
        apply sumMapsAux_allowed_congr
        intro i hi
        have hne : i ≠ ⟨k, hk⟩ := fun h => by
          have hv := congrArg Fin.val h
          change i.val = k at hv
          omega
        simp [updateFun_ne _ _ hne]
      rw [hallow]
      exact sumMapsAux_update_ge k (Nat.le_trans (Nat.le_succ k) hk)
        (updateFun allowed ⟨k, hk⟩ [b₂]) f ⟨k, hk⟩ (Nat.le_refl k) b₁ b₂ w
    · have hlt : j.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hjk (congrArg Fin.val h).symm
      simp only [updateFun_ne _ _ hne]
      apply sumList_congr
      intro v _
      exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v) hlt

theorem sumMapsGen_replace_singleton {m r : Nat} (hr : 0 < r)
    (allowed : Fin m → List (Fin r)) (j : Fin m) (b₁ b₂ : Fin r) (w : (Fin m → Fin r) → Nat) :
    sumMapsGen m r hr (updateFun allowed j [b₁]) (fun g => w (updateFun g j b₂)) =
      sumMapsGen m r hr (updateFun allowed j [b₂]) w :=
  sumMapsAux_replace_singleton m (Nat.le_refl m) allowed _ j j.isLt b₁ b₂ w

theorem sumMapsAux_zero {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r) :
    sumMapsAux m r k hk allowed f (fun _ => 0) = 0 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumMapsAux]
    have hcon : sumList (allowed ⟨k, hk⟩) (fun v =>
        sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v) (fun _ => 0)) =
        sumList (allowed ⟨k, hk⟩) (fun _ => 0) := by
      apply sumList_congr
      intro v _
      exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v)
    rw [hcon, sumList_const]
    simp

theorem sumList_ite_eq_unique {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (c : Nat) :
    sumList l (fun v => if v = a then c else 0) = c := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_nmem, hxs_nd⟩
    simp only [sumList_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have hxs0 : sumList xs (fun v => if v = x then c else 0) = 0 := by
        have : sumList xs (fun v => if v = x then c else 0) = sumList xs (fun _ => 0) := by
          apply sumList_congr
          intro v hv
          have hvx : v ≠ x := fun h => hx_nmem (h ▸ hv)
          simp [hvx]
        rw [this, sumList_const]
        exact Nat.mul_zero xs.length
      omega
    · have ha_xs : a ∈ xs := by
        simp only [List.mem_cons] at ha
        cases ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      have hif : (if x = a then c else 0) = 0 := by simp [hxa]
      rw [hif, ih hxs_nd ha_xs]
      omega

theorem sumMapsAux_unique {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (hnd : ∀ i : Fin m, (allowed i).Nodup)
    (f f₀ : Fin m → Fin r)
    (hmem : ∀ i : Fin m, i.val < k → f₀ i ∈ allowed i)
    (heq_ge : ∀ i : Fin m, k ≤ i.val → f i = f₀ i) (c : Nat) :
    sumMapsAux m r k hk allowed f
      (fun g => if (finListAux m k hk).all (fun i => decide (g i = f₀ i)) then c else 0) = c := by
  induction k generalizing f with
  | zero =>
    simp [sumMapsAux, finListAux]
  | succ k ih =>
    simp only [sumMapsAux, finListAux, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    have hnd_k : (allowed ⟨k, hk⟩).Nodup := hnd ⟨k, hk⟩
    have hmem_k : f₀ ⟨k, hk⟩ ∈ allowed ⟨k, hk⟩ := hmem ⟨k, hk⟩ (Nat.lt_succ_self k)
    have hsplit : ∀ v ∈ allowed ⟨k, hk⟩,
        sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v)
          (fun g => if ((finListAux m k (Nat.le_trans (Nat.le_succ k) hk)).all (fun i => decide (g i = f₀ i)) &&
            decide (g ⟨k, hk⟩ = f₀ ⟨k, hk⟩)) then c else 0) =
        if v = f₀ ⟨k, hk⟩ then c else 0 := by
      intro v hv
      by_cases hvf : v = f₀ ⟨k, hk⟩
      · subst hvf
        simp only [ite_true]
        have hcon : sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ (f₀ ⟨k, hk⟩))
            (fun g => if ((finListAux m k (Nat.le_trans (Nat.le_succ k) hk)).all (fun i => decide (g i = f₀ i)) &&
              decide (g ⟨k, hk⟩ = f₀ ⟨k, hk⟩)) then c else 0) =
            sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ (f₀ ⟨k, hk⟩))
              (fun g => if (finListAux m k (Nat.le_trans (Nat.le_succ k) hk)).all (fun i => decide (g i = f₀ i)) then c else 0) := by
          apply sumMapsAux_congr
          intro g _ hg_eq
          have hgk : g ⟨k, hk⟩ = f₀ ⟨k, hk⟩ := by
            have := hg_eq ⟨k, hk⟩ (Nat.le_refl k)
            simpa [updateFun_self] using this
          simp [hgk]
        rw [hcon]
        apply ih (Nat.le_trans (Nat.le_succ k) hk)
        · intro i hi; exact hmem i (by omega)
        · intro i hi
          by_cases hik : i.val = k
          · have : i = ⟨k, hk⟩ := Fin.ext hik; rw [this, updateFun_self]
          · have hne : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
            rw [updateFun_ne f _ hne]
            exact heq_ge i (by omega)
      · simp only [hvf, ite_false]
        have hzero : sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v)
            (fun g => if ((finListAux m k (Nat.le_trans (Nat.le_succ k) hk)).all (fun i => decide (g i = f₀ i)) &&
              decide (g ⟨k, hk⟩ = f₀ ⟨k, hk⟩)) then c else 0) =
            sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) allowed (updateFun f ⟨k, hk⟩ v) (fun _ => 0) := by
          apply sumMapsAux_congr
          intro g _ hg_eq
          have hgk : g ⟨k, hk⟩ = v := by
            have := hg_eq ⟨k, hk⟩ (Nat.le_refl k)
            simpa [updateFun_self] using this
          simp [hgk, hvf]
        rw [hzero]
        exact sumMapsAux_zero k (Nat.le_trans (Nat.le_succ k) hk) allowed _
    rw [sumList_congr _ _ _ hsplit]
    exact sumList_ite_eq_unique (allowed ⟨k, hk⟩) hnd_k (f₀ ⟨k, hk⟩) hmem_k c

theorem sumMapsGen_unique {m r : Nat} (hr : 0 < r)
    (allowed : Fin m → List (Fin r)) (hnd : ∀ i : Fin m, (allowed i).Nodup)
    (f₀ : Fin m → Fin r) (hmem : ∀ i : Fin m, f₀ i ∈ allowed i) (c : Nat) :
    sumMapsGen m r hr allowed (fun g => if (finList m).all (fun i => decide (g i = f₀ i)) then c else 0) = c := by
  apply sumMapsAux_unique m (Nat.le_refl m) allowed hnd _ f₀ (fun i _ => hmem i)
  intro i hi
  omega

/-! ## Section 3B: Leaf-Peeling Bijection and Moon's Weighted Tree Formula -/

def isTreeOn {r : Nat} (mask : Fin r → Bool) (i : Fin r) (p : Fin r → Fin r) : Bool :=
  decide (p i = i) &&
  (finList r).all (fun a =>
    if mask a then
      if a = i then true
      else mask (p a) && decide (iterate p r a = i)
    else decide (p a = a))

def indegOf {r : Nat} (mask : Fin r → Bool) (i : Fin r) (p : Fin r → Fin r) (b : Fin r) : Nat :=
  sumList (finList r) (fun a => if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0)

def hasIndeg {r : Nat} (mask : Fin r → Bool) (i : Fin r) (p : Fin r → Fin r) (α : Fin r → Nat) : Bool :=
  (finList r).all (fun b => decide (indegOf mask i p b = α b))

def countTreesIndeg {r : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r) (α : Fin r → Nat) : Nat :=
  sumMapsGen r r hr (fun _ => finList r)
    (fun p => if isTreeOn mask i p && hasIndeg mask i p α then 1 else 0)

def seqCount {m r : Nat} (q : Fin m → Fin r) (b : Fin r) : Nat :=
  sumList (finList m) (fun t => if q t = b then 1 else 0)

def countSeqs (m r : Nat) (hr : 0 < r) (mask : Fin r → Bool) (β : Fin r → Nat) : Nat :=
  sumMapsGen m r hr (fun _ => finList r)
    (fun q => if (finList m).all (fun t => mask (q t)) &&
      (finList r).all (fun b => decide (seqCount q b = β b)) then 1 else 0)

theorem all_finList_iff {r : Nat} (P : Fin r → Bool) :
    (finList r).all P = true ↔ ∀ a : Fin r, P a = true := by
  rw [List.all_eq_true]
  constructor
  · intro h a; exact h a (mem_finList a)
  · intro h a _; exact h a

theorem iterate_fixed {α : Type} {f : α → α} {x : α} (hx : f x = x) :
    ∀ k : Nat, iterate f k x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate, hx, ih]

theorem iterate_ge_fixed {α : Type} {f : α → α} {x root : α} (hroot : f root = root)
    {k : Nat} (hk : iterate f k x = root) :
    ∀ m : Nat, k ≤ m → iterate f m x = root := by
  intro m hm
  have hsp : m = (m - k) + k := by omega
  calc iterate f m x
    _ = iterate f ((m - k) + k) x := by rw [← hsp]
    _ = iterate f (m - k) (iterate f k x) := iterate_add f (m - k) k x
    _ = iterate f (m - k) root := by rw [hk]
    _ = root := iterate_fixed hroot (m - k)

theorem tree_stay_in_mask {r : Nat} {mask : Fin r → Bool} {i : Fin r} {p : Fin r → Fin r}
    (htree : isTreeOn mask i p = true) (hmi : mask i = true) :
    ∀ k : Nat, ∀ a : Fin r, mask a = true → mask (iterate p k a) = true := by
  have htree' := Bool.and_eq_true _ _ |>.mp htree
  have hpi : p i = i := of_decide_eq_true htree'.1
  have hall := (all_finList_iff _).mp htree'.2
  intro k
  induction k with
  | zero => intro a ha; exact ha
  | succ k ih =>
    intro a ha
    rw [iterate_succ]
    have hk := ih a ha
    have hspec := hall (iterate p k a)
    simp only [hk, ite_true] at hspec
    by_cases heq : iterate p k a = i
    · rw [heq, hpi]
      exact hmi
    · simp only [heq, ite_false] at hspec
      exact (Bool.and_eq_true _ _ |>.mp hspec).1

theorem pigeonhole_subset {r k : Nat} (mask : Fin r → Bool) (hcnt : countTrue mask = k)
    (g : Fin (k + 1) → Fin r) (hg : ∀ t : Fin (k + 1), mask (g t) = true) :
    ∃ a b : Fin (k + 1), a.val < b.val ∧ g a = g b := by
  let idxOf : Fin r → Nat := fun x =>
    sumList (finListAux r x.val (Nat.le_of_lt x.isLt)) (fun y => if mask y then 1 else 0)
  have hprefix_lt : ∀ x : Fin r, mask x = true → idxOf x < k := by
    intro x hx
    have hsplit : ∀ m (hm : m ≤ r), x.val < m →
        idxOf x + 1 ≤ sumList (finListAux r m hm) (fun y => if mask y then 1 else 0) := by
      intro m
      induction m with
      | zero => intro _ hlt; omega
      | succ m ih =>
        intro hm hlt
        simp only [finListAux, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
        by_cases hxm : x.val = m
        · have heq : x = ⟨m, hm⟩ := Fin.ext hxm
          have h1 : idxOf x = sumList (finListAux r m (Nat.le_trans (Nat.le_succ m) hm))
              (fun y => if mask y then 1 else 0) := by
            dsimp [idxOf]
            subst hxm
            rfl
          rw [← h1, ← heq, hx]
          simp
        · have := ih (Nat.le_trans (Nat.le_succ m) hm) (by omega)
          omega
    have hle := hsplit r (Nat.le_refl r) x.isLt
    change idxOf x + 1 ≤ countTrue mask at hle
    omega
  have hidx_inj : ∀ x y : Fin r, mask x = true → mask y = true → idxOf x = idxOf y → x = y := by
    intro x y hx hy heq
    have hmono : ∀ u v : Fin r, mask u = true → u.val < v.val → idxOf u < idxOf v := by
      intro u v hu hlt
      have hsub : ∀ m (hm : m ≤ r), u.val < m →
          idxOf u + 1 ≤ sumList (finListAux r m hm) (fun z => if mask z then 1 else 0) := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hm h
          simp only [finListAux, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
          by_cases hum : u.val = m
          · have hequ : u = ⟨m, hm⟩ := Fin.ext hum
            have h1 : idxOf u = sumList (finListAux r m (Nat.le_trans (Nat.le_succ m) hm))
                (fun z => if mask z then 1 else 0) := by
              dsimp [idxOf]; subst hum; rfl
            rw [← h1, ← hequ, hu]; simp
          · have := ih (Nat.le_trans (Nat.le_succ m) hm) (by omega); omega
      exact hsub v.val (Nat.le_of_lt v.isLt) hlt
    by_cases hlt : x.val < y.val
    · have := hmono x y hx hlt; omega
    · by_cases hgt : y.val < x.val
      · have := hmono y x hy hgt; omega
      · exact Fin.ext (by omega)
  let g' : Fin (k + 1) → Fin k := fun t => ⟨idxOf (g t), hprefix_lt (g t) (hg t)⟩
  obtain ⟨a, b, hab_lt, hab_eq⟩ := fin_pigeonhole g'
  have hidx_eq : idxOf (g a) = idxOf (g b) := congrArg Fin.val hab_eq
  exact ⟨a, b, hab_lt, hidx_inj (g a) (g b) (hg a) (hg b) hidx_eq⟩

theorem tree_reaches_in_size {r k : Nat} {mask : Fin r → Bool} {i : Fin r} {p : Fin r → Fin r}
    (htree : isTreeOn mask i p = true) (hmi : mask i = true) (hcnt : countTrue mask = k) :
    ∀ a : Fin r, mask a = true → iterate p (k - 1) a = i := by
  intro a ha
  have htree' := Bool.and_eq_true _ _ |>.mp htree
  have hpi : p i = i := of_decide_eq_true htree'.1
  have hall := (all_finList_iff _).mp htree'.2
  cases k with
  | zero =>
    have hle : ∀ l (f : Fin r → Nat), i ∈ l → f i ≤ sumList l f := by
      intro l f hi
      induction l with
      | nil => simp at hi
      | cons y ys ihy =>
        simp only [sumList_cons, List.mem_cons] at hi ⊢
        cases hi with
        | inl h => subst h; omega
        | inr h => have := ihy h; omega
    have hi1 := hle (finList r) (fun x => if mask x then 1 else 0) (mem_finList i)
    simp only [hmi, ite_true] at hi1
    change 1 ≤ countTrue mask at hi1
    omega
  | succ k' =>
    simp only [Nat.succ_sub_one]
    by_cases hreach : iterate p k' a = i
    · exact hreach
    · exfalso
      have hne_all : ∀ t ≤ k', iterate p t a ≠ i := by
        intro t ht heq
        exact hreach (iterate_ge_fixed hpi heq k' ht)
      let mask' := updateBool mask i false
      have hcnt' : countTrue mask' = k' := by
        have h := sumList_update_add (finList r) (nodup_finList r) i (mem_finList i)
          (fun x => if mask x then 1 else 0) (fun x => if mask' x then 1 else 0)
          (fun x _ hne => by simp [mask', updateBool, hne])
        simp only [mask', updateBool, ite_true, hmi] at h
        change countTrue mask' + 1 = countTrue mask + 0 at h
        omega
      have hmem' : ∀ t : Fin (k' + 1), mask' (iterate p t.val a) = true := by
        intro t
        have hmt := tree_stay_in_mask htree hmi t.val a ha
        have hne := hne_all t.val (by omega)
        simp [mask', updateBool, hne, hmt]
      obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ := pigeonhole_subset mask' hcnt' (fun t => iterate p t.val a) hmem'
      have hcycle : ∀ m : Nat, ∃ s < t₂.val, iterate p m a = iterate p s a := by
        apply strong_nat_ind
        intro m ihm
        by_cases hm : m < t₂.val
        · exact ⟨m, hm, rfl⟩
        · have hdiff : m - (t₂.val - t₁.val) < m := by omega
          have s1 : m = (m - t₂.val) + t₂.val := by omega
          have s2 : m - (t₂.val - t₁.val) = (m - t₂.val) + t₁.val := by omega
          have heq : iterate p m a = iterate p (m - (t₂.val - t₁.val)) a := by
            calc iterate p m a
              _ = iterate p ((m - t₂.val) + t₂.val) a := by rw [← s1]
              _ = iterate p (m - t₂.val) (iterate p t₂.val a) := iterate_add p (m - t₂.val) t₂.val a
              _ = iterate p (m - t₂.val) (iterate p t₁.val a) := by rw [← ht_eq]
              _ = iterate p ((m - t₂.val) + t₁.val) a := (iterate_add p (m - t₂.val) t₁.val a).symm
              _ = iterate p (m - (t₂.val - t₁.val)) a := by rw [← s2]
          obtain ⟨s, hs_lt, hs_eq⟩ := ihm _ hdiff
          exact ⟨s, hs_lt, heq.trans hs_eq⟩
      have ha_ne : a ≠ i := hne_all 0 (Nat.zero_le k')
      have hspec := hall a
      simp only [ha, ite_true, ha_ne, ite_false] at hspec
      have hri : iterate p r a = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hspec).2
      obtain ⟨s, hs_lt, hs_eq⟩ := hcycle r
      have hs_ne := hne_all s (by omega)
      rw [hri] at hs_eq
      exact hs_ne hs_eq.symm

theorem countTrue_le_r {r : Nat} (mask : Fin r → Bool) : countTrue mask ≤ r := by
  unfold countTrue
  have hle : ∀ l (f : Fin r → Bool), sumList l (fun x => if f x then 1 else 0) ≤ l.length := by
    intro l f
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [sumList_cons, List.length_cons]
      cases f x <;> simp <;> omega
  calc sumList (finList r) (fun x => if mask x then 1 else 0)
    _ ≤ (finList r).length := hle (finList r) mask
    _ = r := length_finList r

theorem exists_other_in_mask {r : Nat} {mask : Fin r → Bool} {i : Fin r}
    (hcnt : countTrue mask ≥ 2) : ∃ a : Fin r, mask a = true ∧ a ≠ i := by
  by_cases hex : ∃ a : Fin r, mask a = true ∧ a ≠ i
  · exact hex
  · exfalso
    have hall : ∀ a ∈ finList r, (if mask a then 1 else 0) ≤ (if a = i then 1 else 0) := by
      intro a _
      by_cases ha : mask a = true
      · by_cases hai : a = i
        · subst hai; simp [ha]
        · exact absurd ⟨a, ha, hai⟩ hex
      · have haf : mask a = false := by cases hc : mask a <;> simp_all
        simp [haf]
    have hsum_le : ∀ l (f g : Fin r → Nat), (∀ x ∈ l, f x ≤ g x) → sumList l f ≤ sumList l g := by
      intro l f g h
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [sumList_cons]
        have hx := h x List.mem_cons_self
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        omega
    have h1 : countTrue mask ≤ sumList (finList r) (fun a => if a = i then 1 else 0) :=
      hsum_le (finList r) _ _ hall
    have h2 : sumList (finList r) (fun a => if a = i then 1 else 0) = 1 :=
      sumList_ite_eq_unique (finList r) (nodup_finList r) i (mem_finList i) 1
    omega

theorem sumList_mem_ge {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ sumList l f := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [sumList_cons, List.mem_cons] at hx ⊢
    cases hx with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem tree_indeg_root_pos {r : Nat} {mask : Fin r → Bool} {i : Fin r} {p : Fin r → Fin r}
    (htree : isTreeOn mask i p = true) (hmi : mask i = true) (hcnt : countTrue mask ≥ 2) :
    indegOf mask i p i ≥ 1 := by
  obtain ⟨a₀, ha₀_m, ha₀_ne⟩ := exists_other_in_mask (i := i) hcnt
  have htree' := Bool.and_eq_true _ _ |>.mp htree
  have hall := (all_finList_iff _).mp htree'.2
  have hspec := hall a₀
  simp only [ha₀_m, ite_true, ha₀_ne, ite_false] at hspec
  have hri : iterate p r a₀ = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hspec).2
  -- Find minimal `t ≥ 1` with `iterate p t a₀ = i`
  have hex : ∃ t, t ≥ 1 ∧ iterate p t a₀ = i ∧ ∀ s < t, iterate p s a₀ ≠ i := by
    have h0 : ∃ t, iterate p t a₀ = i := ⟨r, hri⟩
    obtain ⟨t, ht⟩ := h0
    have hmin : ∃ t0, iterate p t0 a₀ = i ∧ ∀ s < t0, iterate p s a₀ ≠ i := by
      revert ht
      refine strong_nat_ind (P := fun t => iterate p t a₀ = i →
        ∃ t0, iterate p t0 a₀ = i ∧ ∀ s < t0, iterate p s a₀ ≠ i) ?_ t
      intro t iht ht
      by_cases hprev : ∀ s < t, iterate p s a₀ ≠ i
      · exact ⟨t, ht, hprev⟩
      · have hex_s : ∃ s < t, iterate p s a₀ = i := by
          clear iht ht
          induction t with
          | zero => exfalso; apply hprev; intro s hs; omega
          | succ t' ihs =>
            by_cases ht' : iterate p t' a₀ = i
            · exact ⟨t', Nat.lt_succ_self t', ht'⟩
            · have hprev' : ¬ ∀ s < t', iterate p s a₀ ≠ i := by
                intro h; apply hprev; intro s hs
                by_cases hst : s = t'
                · subst hst; exact ht'
                · exact h s (by omega)
              obtain ⟨s, hs, hfs⟩ := ihs hprev'
              exact ⟨s, by omega, hfs⟩
        obtain ⟨s, hs_lt, hs_eq⟩ := hex_s
        exact iht s hs_lt hs_eq
    obtain ⟨t0, ht0_eq, ht0_prev⟩ := hmin
    have ht0_pos : t0 ≥ 1 := by
      by_cases hz : t0 = 0
      · subst hz; simp [iterate] at ht0_eq; exact absurd ht0_eq ha₀_ne
      · omega
    exact ⟨t0, ht0_pos, ht0_eq, ht0_prev⟩
  obtain ⟨t, ht_pos, ht_eq, ht_prev⟩ := hex
  let a := iterate p (t - 1) a₀
  have ha_m : mask a = true := tree_stay_in_mask htree hmi (t - 1) a₀ ha₀_m
  have ha_ne : a ≠ i := ht_prev (t - 1) (by omega)
  have hpa : p a = i := by
    have hsp : t = (t - 1) + 1 := by omega
    have ht_eq' := ht_eq
    rw [hsp, iterate_succ] at ht_eq'
    exact ht_eq'
  have hmem := sumList_mem_ge (finList r)
    (fun x => if mask x && decide (x ≠ i) && decide (p x = i) then 1 else 0) (mem_finList a)
  have hne_d : decide (a ≠ i) = true := decide_eq_true ha_ne
  simp only [ha_m, hne_d, hpa, decide_true, Bool.true_and, ite_true] at hmem
  exact hmem

theorem pigeonhole_zero_indeg {r k : Nat} (mask : Fin r → Bool) (i : Fin r) (α : Fin r → Nat)
    (hk2 : k ≥ 2) (hcnt : countTrue mask = k) (hmi : mask i = true)
    (hsum : sumList (finList r) α = k - 1) (hai : α i ≥ 1) :
    ∃ j : Fin r, mask j = true ∧ j ≠ i ∧ α j = 0 := by
  by_cases hex : ∃ j : Fin r, mask j = true ∧ j ≠ i ∧ α j = 0
  · exact hex
  · exfalso
    have hge : ∀ x ∈ finList r,
        (if mask x then 1 else 0) ≤ α x := by
      intro x _
      by_cases hx : mask x = true
      · by_cases hxi : x = i
        · subst hxi; simp [hx]; omega
        · by_cases haz : α x = 0
          · exact absurd ⟨x, hx, hxi, haz⟩ hex
          · simp [hx]; omega
      · have hxf : mask x = false := by cases hc : mask x <;> simp_all
        simp [hxf]
    have hsum_le : ∀ l (f g : Fin r → Nat), (∀ x ∈ l, f x ≤ g x) → sumList l f ≤ sumList l g := by
      intro l f g h
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [sumList_cons]
        exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    have h1 : countTrue mask ≤ sumList (finList r) α :=
      hsum_le (finList r) (fun x => if mask x then 1 else 0) α hge
    omega

theorem indegOf_update_leaf {r : Nat} (mask : Fin r → Bool) (i j b : Fin r)
    (hji : j ≠ i) (p' : Fin r → Fin r) (hpj : p' j = j) (hmaskj : mask j = true) :
    let mask' := updateBool mask j false
    let p := updateFun p' j b
    (∀ x : Fin r, x ≠ b → indegOf mask i p x = indegOf mask' i p' x) ∧
    (indegOf mask i p b = indegOf mask' i p' b + 1) := by
  intro mask' p
  have hinj_j : ∀ a ∈ finList r, a ≠ j →
      (if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0) =
      (if mask' a && decide (a ≠ i) && decide (p' a = b) then 1 else 0) := by
    intro a _ hne
    simp [mask', updateBool, p, hne]
  have hother : ∀ x : Fin r, x ≠ b → ∀ a ∈ finList r,
      (if mask a && decide (a ≠ i) && decide (p a = x) then 1 else 0) =
      (if mask' a && decide (a ≠ i) && decide (p' a = x) then 1 else 0) := by
    intro x hxb a _
    by_cases haj : a = j
    · subst haj
      simp [mask', updateBool, p, hxb.symm]
    · simp [mask', updateBool, p, haj]
  constructor
  · intro x hxb
    exact sumList_congr (finList r) _ _ (hother x hxb)
  · have hadd := sumList_update_add (finList r) (nodup_finList r) j (mem_finList j)
      (fun a => if mask' a && decide (a ≠ i) && decide (p' a = b) then 1 else 0)
      (fun a => if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0)
      hinj_j
    have hji_d : decide (j ≠ i) = true := decide_eq_true hji
    simp only [mask', updateBool, p, updateFun_self, hmaskj, hji_d, decide_true, Bool.true_and,
      Bool.false_and, ite_true] at hadd
    change indegOf mask i p b + 0 = indegOf mask' i p' b + 1 at hadd
    omega

theorem isTreeOn_hasIndeg_leaf_iff {r k : Nat} {mask : Fin r → Bool} {i j b : Fin r}
    (hcnt : countTrue mask = k) (hmi : mask i = true) (hmj : mask j = true) (hji : j ≠ i)
    (α : Fin r → Nat) (hαj : α j = 0)
    (p' : Fin r → Fin r) (hpj : p' j = j) :
    let mask' := updateBool mask j false
    let p := updateFun p' j b
    (isTreeOn mask i p && hasIndeg mask i p α) =
      (mask' b && decide (α b ≥ 1) && isTreeOn mask' i p' &&
        hasIndeg mask' i p' (updateFun α b (α b - 1))) := by
  intro mask' p
  by_cases hmb : mask' b = true
  · have hbj : b ≠ j := by
      intro h; subst h; simp [mask', updateBool] at hmb
    have hmb_orig : mask b = true := by
      simp [mask', updateBool, hbj] at hmb
      exact hmb
    by_cases hαb : α b ≥ 1
    · have hmb_d : mask' b = true := hmb
      have hαb_d : decide (α b ≥ 1) = true := decide_eq_true hαb
      simp only [hmb_d, hαb_d, Bool.true_and]
      have hind := indegOf_update_leaf mask i j b hji p' hpj hmj
      have hind_iff : hasIndeg mask i p α = hasIndeg mask' i p' (updateFun α b (α b - 1)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [hasIndeg, all_finList_iff, decide_eq_true_eq]
        constructor
        · intro h x
          by_cases hxb : x = b
          · subst hxb; simp only [updateFun_self]; have h1 := h x; have h2 : indegOf mask i p x = indegOf mask' i p' x + 1 := hind.2; omega
          · simp only [updateFun_ne _ _ hxb]; rw [← hind.1 x hxb]; exact h x
        · intro h x
          by_cases hxb : x = b
          · subst hxb; have h1 := h x; simp only [updateFun_self] at h1; have h2 : indegOf mask i p x = indegOf mask' i p' x + 1 := hind.2; omega
          · have h1 := h x; simp only [updateFun_ne _ _ hxb] at h1; rw [hind.1 x hxb]; exact h1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨htree, hhas⟩
        have hhas' : hasIndeg mask' i p' (updateFun α b (α b - 1)) = true := hind_iff ▸ hhas
        have hind_j : indegOf mask' i p' j = 0 := by
          have hjb : j ≠ b := hbj.symm
          have hthis := (all_finList_iff _).mp hhas' j
          simp only [decide_eq_true_eq, updateFun_ne _ _ hjb] at hthis
          rw [hthis, hαj]
        have hno_hit_j : ∀ a : Fin r, mask' a = true → a ≠ i → p' a ≠ j := by
          intro a ha hai hpa
          have hmem := sumList_mem_ge (finList r)
            (fun x => if mask' x && decide (x ≠ i) && decide (p' x = j) then 1 else 0) (mem_finList a)
          have hai_d : decide (a ≠ i) = true := decide_eq_true hai
          simp only [ha, hai_d, hpa, decide_true, Bool.true_and, ite_true] at hmem
          change 1 ≤ indegOf mask' i p' j at hmem
          omega
        have hiter_eq : ∀ t : Nat, ∀ a : Fin r, mask' a = true →
            iterate p' t a = iterate p t a ∧ mask' (iterate p' t a) = true := by
          have htree_m := Bool.and_eq_true _ _ |>.mp htree
          have hpi : p i = i := of_decide_eq_true htree_m.1
          have hpi' : p' i = i := by
            have := updateFun_ne p' b hji.symm
            rw [← this]; exact hpi
          intro t
          induction t with
          | zero => intro a ha; exact ⟨rfl, ha⟩
          | succ t iht =>
            intro a ha
            obtain ⟨heq_t, hmt⟩ := iht a ha
            have ha_ne_j : iterate p' t a ≠ j := by
              intro heqj; rw [heqj] at hmt; simp [mask', updateBool] at hmt
            have hstep : p' (iterate p' t a) = p (iterate p t a) := by
              rw [← heq_t]
              exact (updateFun_ne p' b ha_ne_j).symm
            have hm_next : mask' (p' (iterate p' t a)) = true := by
              by_cases heqi : iterate p' t a = i
              · rw [heqi, hpi']; simp [mask', updateBool, hji.symm, hmi]
              · have hne_j2 := hno_hit_j _ hmt heqi
                have hm_orig : mask (p (iterate p t a)) = true := by
                  have hhall := (all_finList_iff _).mp htree_m.2
                  have hm_orig_t : mask (iterate p t a) = true := by
                    simp [mask', updateBool, ha_ne_j] at hmt
                    rw [← heq_t]
                    exact hmt
                  have hspec := hhall (iterate p t a)
                  have heqi_p : iterate p t a ≠ i := by rw [← heq_t]; exact heqi
                  simp only [hm_orig_t, ite_true, heqi_p, ite_false] at hspec
                  exact (Bool.and_eq_true _ _ |>.mp hspec).1
                rw [← hstep] at hm_orig
                simp [mask', updateBool, hne_j2, hm_orig]
            rw [iterate_succ, iterate_succ, ← hstep]
            exact ⟨rfl, hm_next⟩
        refine ⟨?_, hhas'⟩
        have htree_m := Bool.and_eq_true _ _ |>.mp htree
        have hpi : p i = i := of_decide_eq_true htree_m.1
        have hhall := (all_finList_iff _).mp htree_m.2
        simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
        refine ⟨by rw [← updateFun_ne p' b hji.symm]; exact hpi, ?_⟩
        intro a
        by_cases hma : mask' a = true
        · simp only [hma, ite_true]
          by_cases hai : a = i
          · simp [hai]
          · simp only [hai, ite_false, Bool.and_eq_true, decide_eq_true_eq]
            have hm1 := (hiter_eq 1 a hma).2
            simp only [iterate] at hm1
            have heqr := (hiter_eq r a hma).1
            have hspec := hhall a
            have hma_orig : mask a = true := by
              have haj : a ≠ j := by intro heqj; subst heqj; simp [mask', updateBool] at hma
              simp [mask', updateBool, haj] at hma
              exact hma
            simp only [hma_orig, ite_true, hai, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hspec
            exact ⟨hm1, heqr.trans hspec.2⟩
        · have hmaf : mask' a = false := by cases hc : mask' a <;> simp_all
          simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq]
          by_cases haj : a = j
          · subst haj; exact hpj
          · have hma_orig_f : mask a = false := by
              simp [mask', updateBool, haj] at hmaf
              exact hmaf
            have hspec := hhall a
            simp only [hma_orig_f, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hspec
            rw [← updateFun_ne p' b haj]
            exact hspec
      · rintro ⟨htree', hhas'⟩
        have hhas : hasIndeg mask i p α = true := hind_iff ▸ hhas'
        have htree'_m := Bool.and_eq_true _ _ |>.mp htree'
        have hpi' : p' i = i := of_decide_eq_true htree'_m.1
        have hhall' := (all_finList_iff _).mp htree'_m.2
        have hmi' : mask' i = true := by simp [mask', updateBool, hji.symm, hmi]
        have hiter_eq : ∀ t : Nat, ∀ a : Fin r, mask' a = true →
            iterate p t a = iterate p' t a := by
          intro t
          induction t with
          | zero => intro a _; rfl
          | succ t iht =>
            intro a ha
            have hmt' : mask' (iterate p' t a) = true := tree_stay_in_mask htree' hmi' t a ha
            have hne_j : iterate p' t a ≠ j := by
              intro h; rw [h] at hmt'; simp [mask', updateBool] at hmt'
            rw [iterate_succ, iterate_succ, iht a ha]
            exact updateFun_ne p' b hne_j
        have hcnt' : countTrue mask' = k - 1 := by
          have h := sumList_update_add (finList r) (nodup_finList r) j (mem_finList j)
            (fun x => if mask x then 1 else 0) (fun x => if mask' x then 1 else 0)
            (fun x _ hne => by simp [mask', updateBool, hne])
          simp only [mask', updateBool, ite_true, hmj] at h
          change countTrue mask' + 1 = countTrue mask + 0 at h
          omega
        refine ⟨?_, hhas⟩
        simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
        refine ⟨by dsimp [p]; rw [updateFun_ne p' b hji.symm]; exact hpi', ?_⟩
        intro a
        by_cases hma : mask a = true
        · simp only [hma, ite_true]
          by_cases hai : a = i
          · simp [hai]
          · simp only [hai, ite_false, Bool.and_eq_true, decide_eq_true_eq]
            by_cases haj : a = j
            · subst haj
              dsimp [p]
              simp only [updateFun_self]
              refine ⟨hmb_orig, ?_⟩
              have hrb : iterate p' (r - 1) b = i := by
                have hle : k - 1 ≤ r := by have := countTrue_le_r mask; omega
                have hreach := tree_reaches_in_size htree' hmi' hcnt' b hmb
                have hkm_le : (k - 1) - 1 ≤ r - 1 := by omega
                exact iterate_ge_fixed hpi' hreach (r - 1) hkm_le
              have hr_pos : r ≥ 1 := by
                have := countTrue_le_r mask; omega
              have hsp : r = (r - 1) + 1 := by omega
              calc iterate (updateFun p' a b) r a
                _ = iterate (updateFun p' a b) ((r - 1) + 1) a := by rw [← hsp]
                _ = iterate (updateFun p' a b) (r - 1) (updateFun p' a b a) := rfl
                _ = iterate (updateFun p' a b) (r - 1) b := by simp
                _ = iterate p' (r - 1) b := hiter_eq (r - 1) b hmb
                _ = i := hrb
            · have hma' : mask' a = true := by simp [mask', updateBool, haj, hma]
              have hspec' := hhall' a
              simp only [hma', ite_true, hai, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hspec'
              have hpa_m : mask (p a) = true := by
                dsimp [p]
                rw [updateFun_ne p' b haj]
                have h1 := hspec'.1
                have hpaj : p' a ≠ j := by intro heqj; rw [heqj] at h1; simp [mask', updateBool] at h1
                simp [mask', updateBool, hpaj] at h1
                exact h1
              exact ⟨hpa_m, (hiter_eq r a hma').trans hspec'.2⟩
        · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
          have haj : a ≠ j := fun h => by subst h; rw [hmj] at hmaf; contradiction
          have hmaf' : mask' a = false := by simp [mask', updateBool, haj, hmaf]
          have hspec' := hhall' a
          simp only [hmaf', Bool.false_eq_true, ite_false, decide_eq_true_eq] at hspec'
          simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq]
          dsimp [p]
          rw [updateFun_ne p' b haj]
          exact hspec'
    · have hαb_f : decide (α b ≥ 1) = false := by
        cases hc : decide (α b ≥ 1) with
        | false => rfl
        | true => exact absurd (of_decide_eq_true hc) hαb
      simp only [hαb_f, Bool.and_false, Bool.false_and]
      cases hc : isTreeOn mask i p && hasIndeg mask i p α with
      | false => rfl
      | true =>
        exfalso
        have hhas := (Bool.and_eq_true _ _ |>.mp hc).2
        have hb_eq := (all_finList_iff _).mp hhas b
        simp only [decide_eq_true_eq] at hb_eq
        have hmem := sumList_mem_ge (finList r)
          (fun a => if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0) (mem_finList j)
        have hji_d : decide (j ≠ i) = true := decide_eq_true hji
        simp only [hmj, hji_d, p, updateFun_self, decide_true, Bool.true_and, ite_true] at hmem
        change 1 ≤ indegOf mask i p b at hmem
        omega
  · have hmbf : mask' b = false := by cases hc : mask' b <;> simp_all
    simp only [hmbf, Bool.false_and]
    cases hc : isTreeOn mask i p && hasIndeg mask i p α with
    | false => rfl
    | true =>
      exfalso
      have htree := (Bool.and_eq_true _ _ |>.mp hc).1
      have htree_m := Bool.and_eq_true _ _ |>.mp htree
      have hhall := (all_finList_iff _).mp htree_m.2
      have hspec := hhall j
      simp only [hmj, ite_true, hji, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hspec
      have hpb : p j = b := updateFun_self p' j b
      have hmb_orig : mask b = true := hpb ▸ hspec.1
      by_cases hbj : b = j
      · have hfix : iterate p r j = j := iterate_fixed (hbj ▸ hpb) r
        rw [hfix] at hspec
        exact hji hspec.2
      · have hmb' : mask' b = true := by simp [mask', updateBool, hbj, hmb_orig]
        rw [hmb'] at hmbf
        contradiction

theorem leaf_peel_tree {r k : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i j : Fin r)
    (hcnt : countTrue mask = k) (hmi : mask i = true) (hmj : mask j = true) (hji : j ≠ i)
    (α : Fin r → Nat) (hαj : α j = 0) :
    let mask' := updateBool mask j false
    countTreesIndeg hr mask i α =
      sumList (finList r) (fun b =>
        if mask' b && decide (α b ≥ 1) then
          countTreesIndeg hr mask' i (updateFun α b (α b - 1))
        else 0) := by
  intro mask'
  unfold countTreesIndeg
  rw [sumMapsGen_peel hr (fun _ => finList r) j]
  apply sumList_congr
  intro b _
  have hprep : sumMapsGen r r hr (updateFun (fun _ => finList r) j [b])
      (fun p => if isTreeOn mask i p && hasIndeg mask i p α then 1 else 0) =
      sumMapsGen r r hr (updateFun (fun _ => finList r) j [b])
      (fun p => if isTreeOn mask i (updateFun (updateFun p j j) j b) &&
        hasIndeg mask i (updateFun (updateFun p j j) j b) α then 1 else 0) := by
    apply sumMapsGen_congr hr
    intro p hp
    have hpj : p j = b := by
      have hmem := hp j
      simp only [updateFun_self, List.mem_singleton] at hmem
      exact hmem
    have heq : updateFun (updateFun p j j) j b = p := by
      funext x; dsimp [updateFun]; by_cases hx : x = j <;> simp [hx, hpj]
    rw [heq]
  rw [hprep]
  rw [sumMapsGen_replace_singleton hr (fun _ => finList r) j b j
    (fun p' => if isTreeOn mask i (updateFun p' j b) && hasIndeg mask i (updateFun p' j b) α then 1 else 0)]
  by_cases hcond : (mask' b && decide (α b ≥ 1)) = true
  · simp only [hcond, ite_true]
    have hstep1 : sumMapsGen r r hr (updateFun (fun _ => finList r) j [j])
        (fun p' => if isTreeOn mask i (updateFun p' j b) && hasIndeg mask i (updateFun p' j b) α then 1 else 0) =
        sumMapsGen r r hr (updateFun (fun _ => finList r) j [j])
        (fun p' => if isTreeOn mask' i p' && hasIndeg mask' i p' (updateFun α b (α b - 1)) then 1 else 0) := by
      apply sumMapsGen_congr hr
      intro p' hp'
      have hpj : p' j = j := by
        have hmem := hp' j
        simp only [updateFun_self, List.mem_singleton] at hmem
        exact hmem
      have hiff := isTreeOn_hasIndeg_leaf_iff hcnt hmi hmj hji α hαj p' hpj (b := b)
      change (isTreeOn mask i (updateFun p' j b) && hasIndeg mask i (updateFun p' j b) α) =
        (mask' b && decide (α b ≥ 1) && isTreeOn mask' i p' &&
          hasIndeg mask' i p' (updateFun α b (α b - 1))) at hiff
      rw [Bool.and_assoc (mask' b && decide (α b ≥ 1)) _ _] at hiff
      rw [hiff, hcond, Bool.true_and]
    rw [hstep1]
    symm
    rw [sumMapsGen_peel hr (fun _ => finList r) j]
    have hpeel : ∀ v ∈ finList r,
        sumMapsGen r r hr (updateFun (fun _ => finList r) j [v])
          (fun p' => if isTreeOn mask' i p' && hasIndeg mask' i p' (updateFun α b (α b - 1)) then 1 else 0) =
        if v = j then
          sumMapsGen r r hr (updateFun (fun _ => finList r) j [j])
            (fun p' => if isTreeOn mask' i p' && hasIndeg mask' i p' (updateFun α b (α b - 1)) then 1 else 0)
        else 0 := by
      intro v _
      by_cases hvj : v = j
      · subst hvj; simp
      · simp only [hvj, ite_false]
        have hzero : sumMapsGen r r hr (updateFun (fun _ => finList r) j [v])
            (fun p' => if isTreeOn mask' i p' && hasIndeg mask' i p' (updateFun α b (α b - 1)) then 1 else 0) =
            sumMapsGen r r hr (updateFun (fun _ => finList r) j [v]) (fun _ => 0) := by
          apply sumMapsGen_congr hr
          intro p' hp'
          have hpv : p' j = v := by
            have hmem := hp' j; simp only [updateFun_self, List.mem_singleton] at hmem; exact hmem
          have htree_f : isTreeOn mask' i p' = false := by
            cases hc : isTreeOn mask' i p' with
            | false => rfl
            | true =>
              exfalso
              have hhall := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp hc).2
              have hspec := hhall j
              have hmj' : mask' j = false := by simp [mask', updateBool]
              simp only [hmj', Bool.false_eq_true, ite_false, decide_eq_true_eq] at hspec
              exact hvj (hpv.symm.trans hspec)
          simp [htree_f]
        rw [hzero]
        exact sumMapsAux_zero r (Nat.le_refl r) _ _
    rw [sumList_congr _ _ _ hpeel]
    exact sumList_ite_eq_unique (finList r) (nodup_finList r) j (mem_finList j) _
  · have hcf : (mask' b && decide (α b ≥ 1)) = false := by cases hc : mask' b && decide (α b ≥ 1) <;> simp_all
    simp only [hcf, Bool.false_eq_true, ite_false]
    have hzero : sumMapsGen r r hr (updateFun (fun _ => finList r) j [j])
        (fun p' => if isTreeOn mask i (updateFun p' j b) && hasIndeg mask i (updateFun p' j b) α then 1 else 0) =
        sumMapsGen r r hr (updateFun (fun _ => finList r) j [j]) (fun _ => 0) := by
      apply sumMapsGen_congr hr
      intro p' hp'
      have hpj : p' j = j := by
        have hmem := hp' j
        simp only [updateFun_self, List.mem_singleton] at hmem
        exact hmem
      have hiff := isTreeOn_hasIndeg_leaf_iff hcnt hmi hmj hji α hαj p' hpj (b := b)
      change (isTreeOn mask i (updateFun p' j b) && hasIndeg mask i (updateFun p' j b) α) =
        (mask' b && decide (α b ≥ 1) && isTreeOn mask' i p' &&
          hasIndeg mask' i p' (updateFun α b (α b - 1))) at hiff
      rw [Bool.and_assoc (mask' b && decide (α b ≥ 1)) _ _] at hiff
      rw [hiff, hcf, Bool.false_and]
      rfl
    rw [hzero]
    exact sumMapsAux_zero r (Nat.le_refl r) _ _

theorem countTreesIndeg_root_zero {r k : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r)
    (hk2 : k ≥ 2) (hcnt : countTrue mask = k) (hmi : mask i = true)
    (α : Fin r → Nat) (hαi : α i = 0) :
    countTreesIndeg hr mask i α = 0 := by
  unfold countTreesIndeg
  have hzero : sumMapsGen r r hr (fun _ => finList r)
      (fun p => if isTreeOn mask i p && hasIndeg mask i p α then 1 else 0) =
      sumMapsGen r r hr (fun _ => finList r) (fun _ => 0) := by
    apply sumMapsGen_congr hr
    intro p _
    cases hc : isTreeOn mask i p && hasIndeg mask i p α with
    | false => rfl
    | true =>
      exfalso
      have hpair := Bool.and_eq_true _ _ |>.mp hc
      have hpos := tree_indeg_root_pos hpair.1 hmi (by omega)
      have heq := (all_finList_iff _).mp hpair.2 i
      simp only [decide_eq_true_eq] at heq
      omega
  rw [hzero]
  exact sumMapsAux_zero r (Nat.le_refl r) _ _

theorem countTreesIndeg_singleton {r : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r)
    (hcnt : countTrue mask = 1) (hmi : mask i = true)
    (α : Fin r → Nat) (hα0 : ∀ b, α b = 0) :
    countTreesIndeg hr mask i α = 1 := by
  -- The unique function `p` with `isTreeOn mask i p = true` is `fun a => a`!
  unfold countTreesIndeg
  have huniq : ∀ p : Fin r → Fin r,
      (if isTreeOn mask i p && hasIndeg mask i p α then 1 else 0) =
      (if (finList r).all (fun a => decide (p a = a)) then 1 else 0) := by
    intro p
    have honly : ∀ a : Fin r, mask a = true → a = i := by
      intro a ha
      by_cases hai : a = i
      · exact hai
      · exfalso
        have hle := sumList_update_add (finList r) (nodup_finList r) i (mem_finList i)
          (fun x => if mask x then 1 else 0) (fun x => if mask x then 1 else 0) (fun _ _ _ => rfl)
        have hge2 : countTrue mask ≥ 2 := by
          have hmem_a := sumList_mem_ge (finList r)
            (fun x => if x = a || x = i then 1 else 0) (mem_finList a)
          have h1 : ∀ x ∈ finList r, (if x = a || x = i then 1 else 0) ≤ (if mask x then 1 else 0) := by
            intro x _
            by_cases hxa : x = a
            · subst hxa; simp [ha]
            · by_cases hxi : x = i
              · subst hxi; simp [hmi]
              · simp [hxa, hxi]
          have hsum_le : ∀ l (f g : Fin r → Nat), (∀ x ∈ l, f x ≤ g x) → sumList l f ≤ sumList l g := by
            intro l f g h
            induction l with
            | nil => simp
            | cons y ys ih =>
              simp only [sumList_cons]
              exact Nat.add_le_add (h y List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem y hz)))
          have hs := hsum_le (finList r) _ _ h1
          have hpair : sumList (finList r) (fun x => if x = a || x = i then 1 else 0) = 2 := by
            have hadd := sumList_update_add (finList r) (nodup_finList r) i (mem_finList i)
              (fun x => if x = a then 1 else 0)
              (fun x => if x = a || x = i then 1 else 0)
              (fun x _ hne => by simp [hne])
            have ha1 : sumList (finList r) (fun x => if x = a then 1 else 0) = 1 :=
              sumList_ite_eq_unique (finList r) (nodup_finList r) a (mem_finList a) 1
            have hia : i ≠ a := fun h => hai h.symm
            have hgi : (if decide (i = a) || decide (i = i) then (1 : Nat) else 0) = 1 := by simp
            have hfi : (if i = a then (1 : Nat) else 0) = 0 := by simp [hia]
            change sumList (finList r) (fun x => if x = a || x = i then 1 else 0) +
                (if i = a then 1 else 0) =
              sumList (finList r) (fun x => if x = a then 1 else 0) +
                (if decide (i = a) || decide (i = i) then 1 else 0) at hadd
            rw [ha1, hgi, hfi] at hadd
            omega
          change sumList (finList r) (fun x => if x = a || x = i then 1 else 0) ≤ countTrue mask at hs
          omega
        omega
    by_cases hid : (finList r).all (fun a => decide (p a = a)) = true
    · simp only [hid, ite_true]
      have hp_id : ∀ a : Fin r, p a = a := fun a => of_decide_eq_true ((all_finList_iff _).mp hid a)
      have htree : isTreeOn mask i p = true := by
        simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
        refine ⟨hp_id i, fun a => ?_⟩
        by_cases hma : mask a = true
        · have hai := honly a hma; subst hai; simp [hma]
        · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
          simp [hmaf, hp_id a]
      have hind : hasIndeg mask i p α = true := by
        simp only [hasIndeg, all_finList_iff, decide_eq_true_eq]
        intro b
        rw [hα0 b]
        unfold indegOf
        have hz : sumList (finList r) (fun a => if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0) =
            sumList (finList r) (fun _ => 0) := by
          apply sumList_congr
          intro a _
          by_cases hma : mask a = true
          · have hai := honly a hma; subst hai; simp
          · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
            simp [hmaf]
        rw [hz, sumList_const]
        exact Nat.mul_zero _
      simp [htree, hind]
    · have hid_f : (finList r).all (fun a => decide (p a = a)) = false := by
        cases hc : (finList r).all (fun a => decide (p a = a)) <;> simp_all
      simp only [hid_f, Bool.false_eq_true, ite_false]
      have htree_f : isTreeOn mask i p = false := by
        cases hc : isTreeOn mask i p with
        | false => rfl
        | true =>
          exfalso
          have htree' := Bool.and_eq_true _ _ |>.mp hc
          have hpi : p i = i := of_decide_eq_true htree'.1
          have hhall := (all_finList_iff _).mp htree'.2
          have hall_id : (finList r).all (fun a => decide (p a = a)) = true := by
            rw [all_finList_iff]
            intro a
            rw [decide_eq_true_eq]
            by_cases hma : mask a = true
            · have hai := honly a hma; subst hai; exact hpi
            · have hmaf : mask a = false := by cases hcc : mask a <;> simp_all
              have hs := hhall a
              simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hs
              exact hs
          rw [hall_id] at hid_f
          contradiction
      simp [htree_f]
  rw [sumMapsGen_congr hr (fun _ => finList r) _ _ (fun p _ => huniq p)]
  exact sumMapsGen_unique hr (fun _ => finList r) (fun _ => nodup_finList r)
    (fun a => a) (fun a => mem_finList a) 1

theorem countSeqs_zero {r : Nat} (hr : 0 < r) (mask : Fin r → Bool)
    (β : Fin r → Nat) :
    countSeqs 0 r hr mask β = if (finList r).all (fun b => decide (β b = 0)) then 1 else 0 := by
  unfold countSeqs sumMapsGen sumMapsAux
  have hall0 : (finList 0).all (fun t => mask (⟨0, hr⟩)) = true := rfl
  have heq : (finList r).all (fun b => decide (seqCount (m := 0) (fun _ => ⟨0, hr⟩) b = β b)) =
      (finList r).all (fun b => decide (β b = 0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [all_finList_iff, decide_eq_true_eq]
    constructor
    · intro h b; have hb := h b; have h0 : seqCount (m := 0) (fun _ => ⟨0, hr⟩) b = 0 := rfl; omega
    · intro h b; have hb := h b; have h0 : seqCount (m := 0) (fun _ => ⟨0, hr⟩) b = 0 := rfl; omega
  dsimp only
  rw [hall0, Bool.true_and, heq]

theorem sumMapsAux_cast_succ {m r : Nat} (k : Nat) (hk : k ≤ m)
    (f : Fin (m + 1) → Fin r) (w : (Fin m → Fin r) → Nat) :
    sumMapsAux (m + 1) r k (Nat.le_trans hk (Nat.le_succ m)) (fun _ => finList r) f
      (fun q => w (fun t => q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩)) =
      sumMapsAux m r k hk (fun _ => finList r)
        (fun t => f ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) w := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumMapsAux]
    apply sumList_congr
    intro v _
    have heq_f : (fun t : Fin m => updateFun f ⟨k, Nat.le_trans hk (Nat.le_succ m)⟩ v
        ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) =
        updateFun (fun t : Fin m => f ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) ⟨k, hk⟩ v := by
      funext t
      dsimp [updateFun]
      by_cases htk : t.val = k
      · have h1 : (⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) =
            ⟨k, Nat.le_trans hk (Nat.le_succ m)⟩ := Fin.ext htk
        have h2 : t = ⟨k, hk⟩ := Fin.ext htk
        simp [h2]
      · have h1 : (⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) ≠
            ⟨k, Nat.le_trans hk (Nat.le_succ m)⟩ := fun h => htk (congrArg Fin.val h)
        have h2 : t ≠ ⟨k, hk⟩ := fun h => htk (congrArg Fin.val h)
        simp [h1, h2]
    rw [← heq_f]
    exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, Nat.le_trans hk (Nat.le_succ m)⟩ v)

theorem sumList_finListAux_cast_succ {m : Nat} (k : Nat) (hk : k ≤ m) (g : Nat → Nat) :
    sumList (finListAux (m + 1) k (Nat.le_trans hk (Nat.le_succ m))) (fun t => g t.val) =
      sumList (finListAux m k hk) (fun t => g t.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finListAux, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
    rw [ih (Nat.le_trans (Nat.le_succ k) hk)]

theorem seqCount_cast_succ {m r : Nat} (q : Fin (m + 1) → Fin r) (x : Fin r) :
    seqCount q x =
      seqCount (fun t : Fin m => q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) x +
        if q ⟨m, Nat.lt_succ_self m⟩ = x then 1 else 0 := by
  unfold seqCount finList
  simp only [finListAux, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
  congr 1
  have hcast := sumList_finListAux_cast_succ m (Nat.le_refl m)
    (fun idx => if h : idx < m + 1 then (if q ⟨idx, h⟩ = x then 1 else 0) else 0)
  have hl : (sumList (finListAux (m + 1) m (Nat.le_succ m)) fun t => if q t = x then 1 else 0) =
      sumList (finListAux (m + 1) m (Nat.le_succ m))
        (fun t => if h : t.val < m + 1 then (if q ⟨t.val, h⟩ = x then 1 else 0) else 0) := by
    apply sumList_congr
    intro t _
    simp [t.isLt]
  have hr_eq : (sumList (finListAux m m (Nat.le_refl m)) fun t =>
        if q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩ = x then 1 else 0) =
      sumList (finListAux m m (Nat.le_refl m))
        (fun t => if h : t.val < m + 1 then (if q ⟨t.val, h⟩ = x then 1 else 0) else 0) := by
    apply sumList_congr
    intro t _
    have htm1 : t.val < m + 1 := Nat.lt_trans t.isLt (Nat.lt_succ_self m)
    simp [htm1]
  rw [hl, hr_eq, hcast]

theorem peel_seq {m r : Nat} (hr : 0 < r) (mask : Fin r → Bool) (j : Fin r)
    (β : Fin r → Nat) (hβj : β j = 0) :
    let mask' := updateBool mask j false
    countSeqs (m + 1) r hr mask β =
      sumList (finList r) (fun b =>
        if mask' b && decide (β b ≥ 1) then
          countSeqs m r hr mask' (updateFun β b (β b - 1))
        else 0) := by
  intro mask'
  unfold countSeqs sumMapsGen
  simp only [sumMapsAux]
  apply sumList_congr
  intro b _
  have hprep : sumMapsAux (m + 1) r m (Nat.le_succ m) (fun _ => finList r)
      (updateFun (fun _ => ⟨0, hr⟩) ⟨m, Nat.lt_succ_self m⟩ b)
      (fun q => if (finList (m + 1)).all (fun t => mask (q t)) &&
        (finList r).all (fun x => decide (seqCount q x = β x)) then 1 else 0) =
      sumMapsAux (m + 1) r m (Nat.le_succ m) (fun _ => finList r)
      (updateFun (fun _ => ⟨0, hr⟩) ⟨m, Nat.lt_succ_self m⟩ b)
      (fun q => if (if mask' b && decide (β b ≥ 1) then
        ((finList m).all (fun t => mask' (q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩)) &&
          (finList r).all (fun x => decide (seqCount (fun t : Fin m => q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) x =
            updateFun β b (β b - 1) x))) else false) then 1 else 0) := by
    apply sumMapsAux_congr
    intro q _ hq_eq
    have hqm : q ⟨m, Nat.lt_succ_self m⟩ = b := by
      have := hq_eq ⟨m, Nat.lt_succ_self m⟩ (Nat.le_refl m)
      simpa [updateFun_self] using this
    let q' : Fin m → Fin r := fun t => q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩
    have hall_m : (finList (m + 1)).all (fun t => mask (q t)) =
        ((finList m).all (fun t => mask (q' t)) && mask b) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true]
      constructor
      · intro h
        rw [List.all_eq_true] at h
        refine ⟨?_, ?_⟩
        · rw [List.all_eq_true]
          intro t _
          exact h ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩ (mem_finList _)
        · rw [← hqm]; exact h ⟨m, Nat.lt_succ_self m⟩ (mem_finList _)
      · rintro ⟨hm', hmb⟩
        rw [List.all_eq_true] at hm' ⊢
        intro t _
        by_cases htm : t.val < m
        · exact hm' ⟨t.val, htm⟩ (mem_finList _)
        · have htlt : t.val < m + 1 := t.isLt
          have heq : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change t.val = m; omega)
          rw [heq, hqm]; exact hmb
    have hsc : ∀ x : Fin r, seqCount q x = seqCount q' x + (if b = x then 1 else 0) := by
      intro x
      have := seqCount_cast_succ q x
      rw [hqm] at this
      exact this
    by_cases hcond : (mask' b && decide (β b ≥ 1)) = true
    · simp only [hcond, ite_true]
      have hmb' : mask' b = true := (Bool.and_eq_true _ _ |>.mp hcond).1
      have hβb : β b ≥ 1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
      have hbj : b ≠ j := fun h => by subst h; simp [mask', updateBool] at hmb'
      have hmb : mask b = true := by simp [mask', updateBool, hbj] at hmb'; exact hmb'
      rw [hall_m, hmb, Bool.and_true]
      have hiff : ((finList m).all (fun t => mask (q' t)) &&
          (finList r).all (fun x => decide (seqCount q x = β x))) =
          ((finList m).all (fun t => mask' (q' t)) &&
          (finList r).all (fun x => decide (seqCount q' x = updateFun β b (β b - 1) x))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, all_finList_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨hm_q, hcnt_q⟩
          have hcnt_q' : ∀ x, seqCount q' x = updateFun β b (β b - 1) x := by
            intro x
            have h1 := hcnt_q x
            have h2 := hsc x
            by_cases hxb : x = b
            · subst hxb; simp only [updateFun_self, ite_true] at h2 ⊢; omega
            · have hbx : b ≠ x := fun h => hxb h.symm
              simp only [updateFun_ne _ _ hxb, hbx, ite_false] at h2 ⊢; omega
          refine ⟨fun t => ?_, hcnt_q'⟩
          have ht_m := hm_q t
          have hne_j : q' t ≠ j := by
            intro hqj
            have hmem := sumList_mem_ge (finList m) (fun s => if q' s = j then 1 else 0) (mem_finList t)
            simp only [hqj, ite_true] at hmem
            have hj_eq := hcnt_q' j
            simp only [updateFun_ne _ _ hbj.symm] at hj_eq
            change 1 ≤ seqCount q' j at hmem
            omega
          simp [mask', updateBool, hne_j, ht_m]
        · rintro ⟨hm'_q, hcnt_q'⟩
          refine ⟨fun t => ?_, fun x => ?_⟩
          · have ht := hm'_q t
            have hne_j : q' t ≠ j := by intro h; rw [h] at ht; simp [mask', updateBool] at ht
            simp [mask', updateBool, hne_j] at ht; exact ht
          · have h1 := hcnt_q' x
            have h2 := hsc x
            by_cases hxb : x = b
            · subst hxb; simp only [updateFun_self, ite_true] at h1 h2; omega
            · have hbx : b ≠ x := fun h => hxb h.symm
              simp only [updateFun_ne _ _ hxb, hbx, ite_false] at h1 h2; omega
      rw [hiff]
    · have hcf : (mask' b && decide (β b ≥ 1)) = false := by cases hc : mask' b && decide (β b ≥ 1) <;> simp_all
      simp only [hcf]
      have hlhs_f : ((finList (m + 1)).all (fun t => mask (q t)) &&
          (finList r).all (fun x => decide (seqCount q x = β x))) = false := by
        cases hc : (finList (m + 1)).all (fun t => mask (q t)) &&
            (finList r).all (fun x => decide (seqCount q x = β x)) with
        | false => rfl
        | true =>
          exfalso
          have hpair := Bool.and_eq_true _ _ |>.mp hc
          have hbm : mask b = true := by
            rw [hall_m] at hpair; exact (Bool.and_eq_true _ _ |>.mp hpair.1).2
          have hb_cnt : seqCount q b = β b := by
            have := (all_finList_iff _).mp hpair.2 b
            exact of_decide_eq_true this
          have hb_ge1 : β b ≥ 1 := by
            have := hsc b; simp only [ite_true] at this; omega
          have hbj : b ≠ j := by intro h; subst h; omega
          have hmb' : mask' b = true := by simp [mask', updateBool, hbj, hbm]
          have hcond_t : (mask' b && decide (β b ≥ 1)) = true := by
            simp [hmb', decide_eq_true hb_ge1]
          rw [hcond_t] at hcf; contradiction
      simp [hlhs_f]
  rw [hprep]
  by_cases hcond : (mask' b && decide (β b ≥ 1)) = true
  · simp only [hcond, ite_true]
    let w : (Fin m → Fin r) → Nat := fun q' =>
      if (finList m).all (fun t => mask' (q' t)) &&
        (finList r).all (fun x => decide (seqCount q' x = updateFun β b (β b - 1) x)) then 1 else 0
    have hcast := sumMapsAux_cast_succ m (Nat.le_refl m)
      (updateFun (fun _ => ⟨0, hr⟩) ⟨m, Nat.lt_succ_self m⟩ b) w
    have hfun : (fun t : Fin m => updateFun (fun (_ : Fin (m + 1)) => (⟨0, hr⟩ : Fin r)) ⟨m, Nat.lt_succ_self m⟩ b
        ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩) = (fun (_ : Fin m) => (⟨0, hr⟩ : Fin r)) := by
      funext t
      have hne : (⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
        intro h; have ht : t.val < m := t.isLt; have hv := congrArg Fin.val h; change t.val = m at hv; omega
      exact updateFun_ne _ _ hne
    rw [hfun] at hcast
    exact hcast
  · have hcf : (mask' b && decide (β b ≥ 1)) = false := by cases hc : mask' b && decide (β b ≥ 1) <;> simp_all
    simp only [hcf]
    have hzero : sumMapsAux (m + 1) r m (Nat.le_succ m) (fun _ => finList r)
        (updateFun (fun _ => ⟨0, hr⟩) ⟨m, Nat.lt_succ_self m⟩ b) (fun _ => 0) = 0 :=
      sumMapsAux_zero m (Nat.le_succ m) _ _
    simpa using hzero

theorem sumList_mem_le {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ sumList l f := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [sumList_cons]
    simp only [List.mem_cons] at ha
    cases ha with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem sumList_indegOf {r : Nat} (mask : Fin r → Bool) (i : Fin r)
    (hmi : mask i = true) (p : Fin r → Fin r) :
    sumList (finList r) (indegOf mask i p) + 1 = countTrue mask := by
  unfold indegOf countTrue
  rw [sumList_comm]
  have h1 : sumList (finList r) (fun a => sumList (finList r) (fun b =>
      if mask a && decide (a ≠ i) && decide (p a = b) then 1 else 0)) =
      sumList (finList r) (fun a => if mask a && decide (a ≠ i) then 1 else 0) := by
    apply sumList_congr
    intro a _
    by_cases hcond : (mask a && decide (a ≠ i)) = true
    · simp only [hcond, Bool.true_and]
      have heq : sumList (finList r) (fun b => if decide (p a = b) = true then 1 else 0) =
          sumList (finList r) (fun b => if b = p a then 1 else 0) := by
        apply sumList_congr
        intro b _
        by_cases h : b = p a <;> simp [h, eq_comm]
      rw [heq]
      exact sumList_ite_eq_unique (finList r) (nodup_finList r) (p a) (mem_finList (p a)) 1
    · have hcf : (mask a && decide (a ≠ i)) = false := by
        cases hc : mask a && decide (a ≠ i) <;> simp_all
      simp only [hcf, Bool.false_and]
      rw [sumList_const]
      exact Nat.mul_zero _
  rw [h1]
  have hadd := sumList_update_add (finList r) (nodup_finList r) i (mem_finList i)
    (fun a => if mask a && decide (a ≠ i) then 1 else 0)
    (fun a => if mask a then 1 else 0)
    (fun a _ hne => by simp [hne])
  have hfi : (if mask i && decide (i ≠ i) then (1 : Nat) else 0) = 0 := by simp
  have hgi : (if mask i then (1 : Nat) else 0) = 1 := by simp [hmi]
  rw [hfi, hgi] at hadd
  change (sumList (finList r) fun a => if mask a = true then 1 else 0) + 0 =
    (sumList (finList r) fun a => if mask a && decide (a ≠ i) then 1 else 0) + 1 at hadd
  omega

theorem sumList_seqCount {m r : Nat} (_hr : 0 < r) (q : Fin m → Fin r) :
    sumList (finList r) (seqCount q) = m := by
  unfold seqCount
  rw [sumList_comm]
  have h1 : sumList (finList m) (fun t => sumList (finList r) (fun b => if q t = b then 1 else 0)) =
      sumList (finList m) (fun _ => 1) := by
    apply sumList_congr
    intro t _
    have heq : sumList (finList r) (fun b => if q t = b then 1 else 0) =
        sumList (finList r) (fun b => if b = q t then 1 else 0) := by
      apply sumList_congr
      intro b _
      by_cases h : b = q t <;> simp [h, eq_comm]
    rw [heq]
    exact sumList_ite_eq_unique (finList r) (nodup_finList r) (q t) (mem_finList (q t)) 1
  rw [h1, sumList_const, length_finList, Nat.mul_one]

theorem countTreesIndeg_sum_ne {r k : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r)
    (hcnt : countTrue mask = k) (hmi : mask i = true) (α : Fin r → Nat)
    (hne : sumList (finList r) α + 1 ≠ k) :
    countTreesIndeg hr mask i α = 0 := by
  unfold countTreesIndeg
  have hzero : sumMapsGen r r hr (fun _ => finList r)
      (fun p => if isTreeOn mask i p && hasIndeg mask i p α then 1 else 0) =
      sumMapsGen r r hr (fun _ => finList r) (fun _ => 0) := by
    apply sumMapsGen_congr hr
    intro p _
    cases hc : isTreeOn mask i p && hasIndeg mask i p α with
    | false => rfl
    | true =>
      exfalso
      have hhas := (Bool.and_eq_true _ _ |>.mp hc).2
      have hind : indegOf mask i p = α := by
        funext b
        exact of_decide_eq_true ((all_finList_iff _).mp hhas b)
      have hsum := sumList_indegOf mask i hmi p
      rw [hind, hcnt] at hsum
      exact hne hsum
  rw [hzero]
  exact sumMapsAux_zero r (Nat.le_refl r) _ _

theorem countSeqs_sum_ne {m r : Nat} (hr : 0 < r) (mask : Fin r → Bool)
    (β : Fin r → Nat) (hne : sumList (finList r) β ≠ m) :
    countSeqs m r hr mask β = 0 := by
  unfold countSeqs
  have hzero : sumMapsGen m r hr (fun _ => finList r)
      (fun q => if (finList m).all (fun t => mask (q t)) &&
        (finList r).all (fun b => decide (seqCount q b = β b)) then 1 else 0) =
      sumMapsGen m r hr (fun _ => finList r) (fun _ => 0) := by
    apply sumMapsGen_congr hr
    intro q _
    cases hc : (finList m).all (fun t => mask (q t)) &&
        (finList r).all (fun b => decide (seqCount q b = β b)) with
    | false => rfl
    | true =>
      exfalso
      have hsc := (Bool.and_eq_true _ _ |>.mp hc).2
      have hβ : seqCount q = β := by
        funext b
        exact of_decide_eq_true ((all_finList_iff _).mp hsc b)
      have hsum := sumList_seqCount hr q
      rw [hβ] at hsum
      exact hne hsum
  rw [hzero]
  exact sumMapsAux_zero m (Nat.le_refl m) _ _

theorem sumList_updateFun_sub1 {r : Nat} (α : Fin r → Nat) (x : Fin r) (hx : α x ≥ 1) :
    sumList (finList r) (updateFun α x (α x - 1)) + 1 = sumList (finList r) α := by
  have h := sumList_update_add (finList r) (nodup_finList r) x (mem_finList x)
    α (updateFun α x (α x - 1)) (fun y _ hne => updateFun_ne α _ hne)
  simp only [updateFun_self] at h
  omega

theorem countTreesIndeg_eq_countSeqs {m r : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r)
    (hcnt : countTrue mask = m + 2) (hmi : mask i = true)
    (α : Fin r → Nat) (hαi : α i ≥ 1) :
    countTreesIndeg hr mask i α = countSeqs m r hr mask (updateFun α i (α i - 1)) := by
  induction m generalizing mask α with
  | zero =>
    by_cases hsum : sumList (finList r) α = 1
    · obtain ⟨j, hmj, hji, hαj⟩ :=
        pigeonhole_zero_indeg mask i α (by omega) hcnt hmi (by omega) hαi
      have hpeel := leaf_peel_tree hr mask i j hcnt hmi hmj hji α hαj
      rw [hpeel]
      let mask' := updateBool mask j false
      have hcnt' : countTrue mask' = 1 := by
        have h := sumList_update_add (finList r) (nodup_finList r) j (mem_finList j)
          (fun x => if mask x then 1 else 0) (fun x => if mask' x then 1 else 0)
          (fun x _ hne => by simp [mask', updateBool, hne])
        simp only [mask', updateBool, ite_true, hmj] at h
        change countTrue mask' + 1 = countTrue mask + 0 at h
        omega
      have hmi' : mask' i = true := by simp [mask', updateBool, hji.symm, hmi]
      have hα_i1 : α i = 1 := by
        have hmem := sumList_mem_le (finList r) α (mem_finList i)
        omega
      have hα_other0 : ∀ b : Fin r, b ≠ i → α b = 0 := by
        intro b hbi
        have hadd := sumList_update_add (finList r) (nodup_finList r) b (mem_finList b)
          α (updateFun α b 0) (fun x _ hne => updateFun_ne α 0 hne)
        simp only [updateFun_self] at hadd
        have hmem_i : (updateFun α b 0) i ≤ sumList (finList r) (updateFun α b 0) :=
          sumList_mem_le (finList r) (updateFun α b 0) (mem_finList i)
        rw [updateFun_ne α 0 hbi.symm] at hmem_i
        omega
      have hterms : ∀ b ∈ finList r,
          (if mask' b && decide (α b ≥ 1) then countTreesIndeg hr mask' i (updateFun α b (α b - 1)) else 0) =
          if b = i then 1 else 0 := by
        intro b _
        by_cases hbi : b = i
        · subst hbi
          simp only [hmi', hαi, decide_eq_true, Bool.true_and, ite_true]
          have hzero_fn : ∀ x, updateFun α b (α b - 1) x = 0 := by
            intro x
            by_cases hxb : x = b
            · subst hxb; simp [hα_i1]
            · simp [hxb, hα_other0 x hxb]
          exact countTreesIndeg_singleton hr mask' b hcnt' hmi' _ hzero_fn
        · have hb0 := hα_other0 b hbi
          simp [hbi, hb0]
      rw [sumList_congr (finList r) _ _ hterms]
      rw [sumList_ite_eq_unique (finList r) (nodup_finList r) i (mem_finList i) 1]
      rw [countSeqs_zero]
      have hall0 : (finList r).all (fun b => decide (updateFun α i (α i - 1) b = 0)) = true := by
        rw [all_finList_iff]
        intro b
        rw [decide_eq_true_eq]
        by_cases hbi : b = i
        · subst hbi; simp [hα_i1]
        · simp [hbi, hα_other0 b hbi]
      simp [hall0]
    · have hne1 : sumList (finList r) α + 1 ≠ 2 := by omega
      rw [countTreesIndeg_sum_ne hr mask i hcnt hmi α hne1]
      have hsum_sub := sumList_updateFun_sub1 α i hαi
      have hne2 : sumList (finList r) (updateFun α i (α i - 1)) ≠ 0 := by omega
      rw [countSeqs_sum_ne hr mask _ hne2]
  | succ m ih =>
    by_cases hsum : sumList (finList r) α = m + 2
    · obtain ⟨j, hmj, hji, hαj⟩ :=
        pigeonhole_zero_indeg mask i α (by omega) hcnt hmi (by omega) hαi
      have hcnt' : countTrue (updateBool mask j false) = m + 2 := by
        have h := sumList_update_add (finList r) (nodup_finList r) j (mem_finList j)
          (fun x => if mask x then 1 else 0) (fun x => if updateBool mask j false x then 1 else 0)
          (fun x _ hne => by simp [updateBool, hne])
        simp only [updateBool, ite_true, hmj] at h
        change countTrue (updateBool mask j false) + 1 = countTrue mask + 0 at h
        omega
      have hmi' : updateBool mask j false i = true := by simp [updateBool, hji.symm, hmi]
      have hβj : updateFun α i (α i - 1) j = 0 := by simp [updateFun_ne _ _ hji, hαj]
      rw [leaf_peel_tree hr mask i j hcnt hmi hmj hji α hαj]
      rw [peel_seq hr mask j (updateFun α i (α i - 1)) hβj]
      apply sumList_congr
      intro b _
      by_cases hbi : b = i
      · subst hbi
        by_cases hai1 : α b = 1
        · have htree0 : countTreesIndeg hr (updateBool mask j false) b (updateFun α b 0) = 0 := by
            apply countTreesIndeg_root_zero hr (updateBool mask j false) b (by omega) hcnt' hmi'
            simp
          simp [htree0, hai1]
        · have hai2 : α b ≥ 2 := by omega
          have hβb : updateFun α b (α b - 1) b ≥ 1 := by simp; omega
          have hda : decide (α b ≥ 1) = true := decide_eq_true (by omega)
          have hdb : decide (updateFun α b (α b - 1) b ≥ 1) = true := decide_eq_true hβb
          simp only [hmi', hda, hdb, Bool.true_and, ite_true]
          rw [ih (updateBool mask j false) hcnt' hmi' (updateFun α b (α b - 1)) (by simp; omega)]
      · have hβb : updateFun α i (α i - 1) b = α b := updateFun_ne α _ hbi
        by_cases hcond : (updateBool mask j false b && decide (α b ≥ 1)) = true
        · have hcond' : (updateBool mask j false b && decide (updateFun α i (α i - 1) b ≥ 1)) = true := by
            rw [hβb]; exact hcond
          simp only [hcond, hcond', ite_true]
          have hα'_i : updateFun α b (α b - 1) i ≥ 1 := by
            rw [updateFun_ne _ _ (fun h => hbi h.symm)]
            exact hαi
          rw [ih (updateBool mask j false) hcnt' hmi' (updateFun α b (α b - 1)) hα'_i]
          have hcomm : updateFun (updateFun α b (α b - 1)) i (updateFun α b (α b - 1) i - 1) =
              updateFun (updateFun α i (α i - 1)) b (updateFun α i (α i - 1) b - 1) := by
            rw [updateFun_ne _ _ (fun h => hbi h.symm), hβb]
            exact updateFun_comm α hbi (α b - 1) (α i - 1)
          rw [hcomm]
        · have hcf : (updateBool mask j false b && decide (α b ≥ 1)) = false := by
            cases hc : updateBool mask j false b && decide (α b ≥ 1) <;> simp_all
          have hcf' : (updateBool mask j false b && decide (updateFun α i (α i - 1) b ≥ 1)) = false := by
            rw [hβb]; exact hcf
          simp only [hcf, hcf', Bool.false_eq_true, ite_false]
    · have hne1 : sumList (finList r) α + 1 ≠ m + 3 := by omega
      rw [countTreesIndeg_sum_ne hr mask i hcnt hmi α hne1]
      have hsum_sub := sumList_updateFun_sub1 α i hαi
      have hne2 : sumList (finList r) (updateFun α i (α i - 1)) ≠ m + 1 := by omega
      rw [countSeqs_sum_ne hr mask _ hne2]

theorem prodList_finListAux_cast_succ {m : Nat} (k : Nat) (hk : k ≤ m) (g : Nat → Nat) :
    prodList (finListAux (m + 1) k (Nat.le_trans hk (Nat.le_succ m))) (fun t => g t.val) =
      prodList (finListAux m k hk) (fun t => g t.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finListAux, prodList_append, prodList_cons, prodList_nil, Nat.mul_one]
    rw [ih (Nat.le_trans (Nat.le_succ k) hk)]

theorem prodList_mul_at {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (v : α) (hv : v ∈ l) (f : α → Nat) (c : Nat) :
    prodList l (fun b => if b = v then f b * c else f b) = prodList l f * c := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_nmem, hxs_nd⟩
    simp only [prodList_cons]
    by_cases hxv : x = v
    · subst hxv
      simp only [ite_true]
      have hxs : prodList xs (fun b => if b = x then f b * c else f b) = prodList xs f := by
        apply prodList_congr
        intro y hy
        have hyx : y ≠ x := fun h => hx_nmem (h ▸ hy)
        simp [hyx]
      rw [hxs]
      ac_rfl
    · have hv_xs : v ∈ xs := by
        simp only [List.mem_cons] at hv
        cases hv with
        | inl h => exact absurd h.symm hxv
        | inr h => exact h
      simp only [hxv, ite_false]
      rw [ih hxs_nd hv_xs]
      ac_rfl

theorem prod_seq_eq_pow_count {m r : Nat} (q : Fin m → Fin r) (wt : Fin r → Nat) :
    prodList (finList m) (fun t => wt (q t)) =
      prodList (finList r) (fun b => wt b ^ seqCount q b) := by
  induction m with
  | zero =>
    simp only [finList, finListAux, prodList_nil]
    symm
    have h1 : prodList (finListAux r r (Nat.le_refl r)) (fun b => wt b ^ seqCount q b) =
        prodList (finListAux r r (Nat.le_refl r)) (fun _ => 1) := by
      apply prodList_congr
      intro b _
      have h0 : seqCount q b = 0 := rfl
      rw [h0, Nat.pow_zero]
    rw [h1, prodList_const, Nat.one_pow]
  | succ m ih =>
    let q' : Fin m → Fin r := fun t => q ⟨t.val, Nat.lt_trans t.isLt (Nat.lt_succ_self m)⟩
    have hlhs : prodList (finList (m + 1)) (fun t => wt (q t)) =
        prodList (finList m) (fun t => wt (q' t)) * wt (q ⟨m, Nat.lt_succ_self m⟩) := by
      unfold finList
      simp only [finListAux, prodList_append, prodList_cons, prodList_nil, Nat.mul_one]
      congr 1
      have hcast := prodList_finListAux_cast_succ m (Nat.le_refl m)
        (fun idx => if h : idx < m + 1 then wt (q ⟨idx, h⟩) else 0)
      have h1 : prodList (finListAux (m + 1) m (Nat.le_succ m)) (fun t => wt (q t)) =
          prodList (finListAux (m + 1) m (Nat.le_succ m))
            (fun t => if h : t.val < m + 1 then wt (q ⟨t.val, h⟩) else 0) := by
        apply prodList_congr; intro t _; simp [t.isLt]
      have h2 : prodList (finListAux m m (Nat.le_refl m)) (fun t => wt (q' t)) =
          prodList (finListAux m m (Nat.le_refl m))
            (fun t => if h : t.val < m + 1 then wt (q ⟨t.val, h⟩) else 0) := by
        apply prodList_congr; intro t _; have htm : t.val < m + 1 := Nat.lt_trans t.isLt (Nat.lt_succ_self m); simp [htm, q']
      rw [h1, h2, hcast]
    rw [hlhs, ih q']
    let b₀ := q ⟨m, Nat.lt_succ_self m⟩
    have hmul := prodList_mul_at (finList r) (nodup_finList r) b₀ (mem_finList b₀)
      (fun b => wt b ^ seqCount q' b) (wt b₀)
    rw [← hmul]
    apply prodList_congr
    intro b _
    have hsc := seqCount_cast_succ q b
    rw [hsc]
    by_cases hbb : b = b₀
    · subst hbb; simp [b₀, q', Nat.pow_succ]
    · have hne : b₀ ≠ b := fun h => hbb h.symm
      simp [b₀, q', hbb, hne]

theorem moon_weighted_tree_sum {m r : Nat} (hr : 0 < r) (mask : Fin r → Bool) (i : Fin r)
    (hcnt : countTrue mask = m + 2) (hmi : mask i = true) (wt : Fin r → Nat) :
    sumMapsGen r r hr (fun _ => finList r)
      (fun p => if isTreeOn mask i p then
        prodList (finList r) (fun b => wt b ^ indegOf mask i p b) else 0) =
      wt i * (sumList (finList r) (fun x => if mask x then wt x else 0)) ^ m := by
  have hm2 : 0 < m + 2 := by omega
  let f₀ : (Fin r → Fin r) → Fin r → Fin (m + 2) := fun p b =>
    ⟨indegOf mask i p b, by
      have h1 := sumList_mem_le (finList r) (indegOf mask i p) (mem_finList b)
      have h2 := sumList_indegOf mask i hmi p
      omega⟩
  have hlhs_part : sumMapsGen r r hr (fun _ => finList r)
      (fun p => if isTreeOn mask i p then
        prodList (finList r) (fun b => wt b ^ indegOf mask i p b) else 0) =
      sumMapsGen r r hr (fun _ => finList r) (fun p =>
        sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
          if isTreeOn mask i p && hasIndeg mask i p (fun b => (α b).val) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0)) := by
    apply sumMapsGen_congr hr
    intro p _
    by_cases ht : isTreeOn mask i p = true
    · simp only [ht, ite_true, Bool.true_and]
      have heq_inner : sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
          if hasIndeg mask i p (fun b => (α b).val) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0) =
          sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
            if (finList r).all (fun b => decide (α b = f₀ p b)) then
              prodList (finList r) (fun b => wt b ^ indegOf mask i p b)
            else 0) := by
        apply sumMapsGen_congr hm2
        intro α _
        by_cases ha : (finList r).all (fun b => decide (α b = f₀ p b)) = true
        · have hall : ∀ b : Fin r, α b = f₀ p b := fun b => of_decide_eq_true ((all_finList_iff _).mp ha b)
          have hval : ∀ b : Fin r, (α b).val = indegOf mask i p b := fun b => congrArg Fin.val (hall b)
          have hhas : hasIndeg mask i p (fun b => (α b).val) = true := by
            rw [hasIndeg, all_finList_iff]; intro b; simp [hval b]
          simp only [ha, hhas, ite_true]
          apply prodList_congr; intro b _; rw [hval b]
        · have haf : (finList r).all (fun b => decide (α b = f₀ p b)) = false := by
            cases hc : (finList r).all (fun b => decide (α b = f₀ p b)) <;> simp_all
          have hhas_f : hasIndeg mask i p (fun b => (α b).val) = false := by
            cases hc : hasIndeg mask i p (fun b => (α b).val) with
            | false => rfl
            | true =>
              exfalso
              have hall : (finList r).all (fun b => decide (α b = f₀ p b)) = true := by
                rw [all_finList_iff]; intro b; rw [decide_eq_true_eq]
                apply Fin.ext
                exact (of_decide_eq_true ((all_finList_iff _).mp hc b)).symm
              rw [hall] at haf; contradiction
          simp [haf, hhas_f]
      rw [heq_inner]
      symm
      exact sumMapsGen_unique hm2 (fun _ => finList (m + 2)) (fun _ => nodup_finList (m + 2))
        (f₀ p) (fun _ => mem_finList _) _
    · have htf : isTreeOn mask i p = false := by cases hc : isTreeOn mask i p <;> simp_all
      simp only [htf, Bool.false_eq_true, ite_false, Bool.false_and]
      symm
      exact sumMapsAux_zero r (Nat.le_refl r) _ _
  rw [hlhs_part, sumMapsGen_comm hr hm2]
  have hlhs_simp : sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
      sumMapsGen r r hr (fun _ => finList r) (fun p =>
        if isTreeOn mask i p && hasIndeg mask i p (fun b => (α b).val) then
          prodList (finList r) (fun b => wt b ^ (α b).val)
        else 0)) =
      sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
        prodList (finList r) (fun b => wt b ^ (α b).val) *
          countTreesIndeg hr mask i (fun b => (α b).val)) := by
    apply sumMapsGen_congr hm2
    intro α _
    have hmul : sumMapsGen r r hr (fun _ => finList r) (fun p =>
        if isTreeOn mask i p && hasIndeg mask i p (fun b => (α b).val) then
          prodList (finList r) (fun b => wt b ^ (α b).val)
        else 0) =
        sumMapsGen r r hr (fun _ => finList r) (fun p =>
          prodList (finList r) (fun b => wt b ^ (α b).val) *
            (if isTreeOn mask i p && hasIndeg mask i p (fun b => (α b).val) then 1 else 0)) := by
      apply sumMapsGen_congr hr; intro p _
      cases isTreeOn mask i p && hasIndeg mask i p (fun b => (α b).val) <;> simp
    rw [hmul, sumMapsGen_mul_left]
    rfl
  rw [hlhs_simp]
  -- Now rewrite RHS via sumMapsGen_prod and sumMapsGen_comm
  have hrhs_pow : (sumList (finList r) (fun x => if mask x then wt x else 0)) ^ m =
      sumMapsGen m r hr (fun _ => finList r) (fun q =>
        if (finList m).all (fun t => mask (q t)) then
          prodList (finList r) (fun b => wt b ^ seqCount q b)
        else 0) := by
    have hprod := sumMapsGen_prod hr (m := m) (fun _ => finList r)
      (fun _ x => if mask x then wt x else 0)
    have hconst : prodList (finList m) (fun _ => sumList (finList r) (fun x => if mask x then wt x else 0)) =
        (sumList (finList r) (fun x => if mask x then wt x else 0)) ^ m := by
      rw [prodList_const, length_finList]
    rw [← hconst, ← hprod]
    apply sumMapsGen_congr hr
    intro q _
    by_cases hq : (finList m).all (fun t => mask (q t)) = true
    · simp only [hq, ite_true]
      have h1 : prodList (finList m) (fun t => if mask (q t) then wt (q t) else 0) =
          prodList (finList m) (fun t => wt (q t)) := by
        apply prodList_congr; intro t _; simp [(all_finList_iff _).mp hq t]
      rw [h1, prod_seq_eq_pow_count]
    · have hqf : (finList m).all (fun t => mask (q t)) = false := by
        cases hc : (finList m).all (fun t => mask (q t)) <;> simp_all
      simp only [hqf, Bool.false_eq_true, ite_false]
      have hex : ∃ t : Fin m, mask (q t) = false := by
        clear hprod hconst
        by_cases h : ∃ t : Fin m, mask (q t) = false
        · exact h
        · exfalso
          have hall : (finList m).all (fun t => mask (q t)) = true := by
            rw [all_finList_iff]; intro t
            cases hc : mask (q t)
            · exact absurd ⟨t, hc⟩ h
            · rfl
          rw [hall] at hqf; contradiction
      obtain ⟨t₀, ht₀⟩ := hex
      have hmem0 : (if mask (q t₀) then wt (q t₀) else 0) = 0 := by simp [ht₀]
      clear hprod hconst
      have hzero_prod : ∀ (l : List (Fin m)) (g : Fin m → Nat),
          (∃ t ∈ l, g t = 0) → prodList l g = 0 := by
        intro l g ⟨t, ht_in, hgt⟩
        induction l with
        | nil => simp at ht_in
        | cons x xs ih =>
          simp only [prodList_cons]
          simp only [List.mem_cons] at ht_in
          cases ht_in with
          | inl h => subst h; rw [hgt, Nat.zero_mul]
          | inr h => rw [ih h, Nat.mul_zero]
      exact hzero_prod (finList m) _ ⟨t₀, mem_finList t₀, by simp [ht₀]⟩
  rw [hrhs_pow, ← sumMapsGen_mul_left]
  let g₀ : (Fin m → Fin r) → Fin r → Fin (m + 2) := fun q b =>
    ⟨seqCount q b + (if b = i then 1 else 0), by
      have h1 := sumList_mem_le (finList r) (seqCount q) (mem_finList b)
      have h2 := sumList_seqCount hr q
      have h3 : (if b = i then 1 else 0) ≤ 1 := by by_cases hbi : b = i <;> simp [hbi]
      omega⟩
  have hrhs_part : sumMapsGen m r hr (fun _ => finList r) (fun q =>
      wt i * (if (finList m).all (fun t => mask (q t)) then
        prodList (finList r) (fun b => wt b ^ seqCount q b) else 0)) =
      sumMapsGen m r hr (fun _ => finList r) (fun q =>
        sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
          if (finList m).all (fun t => mask (q t)) &&
              decide ((α i).val ≥ 1) &&
              (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0)) := by
    apply sumMapsGen_congr hr
    intro q _
    by_cases hq : (finList m).all (fun t => mask (q t)) = true
    · simp only [hq, ite_true, Bool.true_and]
      have hmul_at := prodList_mul_at (finList r) (nodup_finList r) i (mem_finList i)
        (fun b => wt b ^ seqCount q b) (wt i)
      have hpow_g0 : wt i * prodList (finList r) (fun b => wt b ^ seqCount q b) =
          prodList (finList r) (fun b => wt b ^ (g₀ q b).val) := by
        rw [Nat.mul_comm, ← hmul_at]
        apply prodList_congr; intro b _
        by_cases hbi : b = i
        · subst hbi; simp [g₀, Nat.pow_succ]
        · simp [g₀, hbi]
      rw [hpow_g0]
      have heq_inner : sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
          if decide ((α i).val ≥ 1) &&
              (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0) =
          sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
            if (finList r).all (fun b => decide (α b = g₀ q b)) then
              prodList (finList r) (fun b => wt b ^ (g₀ q b).val)
            else 0) := by
        apply sumMapsGen_congr hm2
        intro α _
        have hcond_iff : (decide ((α i).val ≥ 1) &&
            (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b))) =
            (finList r).all (fun b => decide (α b = g₀ q b)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, all_finList_iff, decide_eq_true_eq]
          constructor
          · rintro ⟨hai, hsc⟩ b
            apply Fin.ext
            have hb := hsc b
            dsimp [g₀]
            by_cases hbi : b = i
            · subst hbi; simp only [updateFun_self] at hb; simp; omega
            · simp only [updateFun_ne _ _ hbi] at hb; simp [hbi]; omega
          · intro hall
            refine ⟨?_, fun b => ?_⟩
            · have hi := congrArg Fin.val (hall i)
              dsimp [g₀] at hi; simp at hi
              omega
            · have hb := congrArg Fin.val (hall b)
              dsimp [g₀] at hb
              by_cases hbi : b = i
              · subst hbi; simp only [updateFun_self]; simp at hb; omega
              · simp only [updateFun_ne _ _ hbi]; simp [hbi] at hb; omega
        rw [hcond_iff]
        by_cases hall : (finList r).all (fun b => decide (α b = g₀ q b)) = true
        · simp only [hall, ite_true]
          apply prodList_congr; intro b _
          rw [of_decide_eq_true ((all_finList_iff _).mp hall b)]
        · have hallf : (finList r).all (fun b => decide (α b = g₀ q b)) = false := by
            cases hc : (finList r).all (fun b => decide (α b = g₀ q b)) <;> simp_all
          simp [hallf]
      rw [heq_inner]
      symm
      exact sumMapsGen_unique hm2 (fun _ => finList (m + 2)) (fun _ => nodup_finList (m + 2))
        (g₀ q) (fun _ => mem_finList _) _
    · have hqf : (finList m).all (fun t => mask (q t)) = false := by
        cases hc : (finList m).all (fun t => mask (q t)) <;> simp_all
      simp only [hqf, Bool.false_eq_true, ite_false, Nat.mul_zero, Bool.false_and]
      symm
      exact sumMapsAux_zero r (Nat.le_refl r) _ _
  rw [hrhs_part, sumMapsGen_comm hr hm2]
  have hrhs_simp : sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
      sumMapsGen m r hr (fun _ => finList r) (fun q =>
        if (finList m).all (fun t => mask (q t)) &&
            decide ((α i).val ≥ 1) &&
            (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then
          prodList (finList r) (fun b => wt b ^ (α b).val)
        else 0)) =
      sumMapsGen r (m + 2) hm2 (fun _ => finList (m + 2)) (fun α =>
        prodList (finList r) (fun b => wt b ^ (α b).val) *
          (if (α i).val ≥ 1 then countSeqs m r hr mask (updateFun (fun x => (α x).val) i ((α i).val - 1)) else 0)) := by
    apply sumMapsGen_congr hm2
    intro α _
    by_cases hai : (α i).val ≥ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hai)]
      have hai_d : decide ((α i).val ≥ 1) = true := decide_eq_true hai
      have hmul : sumMapsGen m r hr (fun _ => finList r) (fun q =>
          if (finList m).all (fun t => mask (q t)) && decide ((α i).val ≥ 1) &&
              (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0) =
          sumMapsGen m r hr (fun _ => finList r) (fun q =>
            prodList (finList r) (fun b => wt b ^ (α b).val) *
              (if (finList m).all (fun t => mask (q t)) &&
                  (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then 1 else 0)) := by
        apply sumMapsGen_congr hr; intro q _
        simp only [hai_d, Bool.and_true]
        cases (finList m).all (fun t => mask (q t)) &&
            (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) <;> simp
      rw [hmul, sumMapsGen_mul_left]
      rfl
    · have haif : decide ((α i).val ≥ 1) = false := by
        cases hc : decide ((α i).val ≥ 1) with
        | false => rfl
        | true => exact absurd (of_decide_eq_true hc) hai
      rw [ite_eq_right_of_eq_false _ _ (eq_false hai), Nat.mul_zero]
      have hzero : sumMapsGen m r hr (fun _ => finList r) (fun q =>
          if (finList m).all (fun t => mask (q t)) && decide ((α i).val ≥ 1) &&
              (finList r).all (fun b => decide (seqCount q b = updateFun (fun x => (α x).val) i ((α i).val - 1) b)) then
            prodList (finList r) (fun b => wt b ^ (α b).val)
          else 0) =
          sumMapsGen m r hr (fun _ => finList r) (fun _ => 0) := by
        apply sumMapsGen_congr hr; intro q _; simp [haif]
      rw [hzero]
      exact sumMapsAux_zero m (Nat.le_refl m) _ _
  rw [hrhs_simp]
  apply sumMapsGen_congr hm2
  intro α _
  by_cases hai : (α i).val ≥ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hai)]
    rw [countTreesIndeg_eq_countSeqs hr mask i hcnt hmi (fun b => (α b).val) hai]
  · have hai0 : (α i).val = 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hai), Nat.mul_zero]
    rw [countTreesIndeg_root_zero hr mask i (by omega) hcnt hmi (fun b => (α b).val) hai0, Nat.mul_zero]

/-! ## Section 3C: Rooted Tree Extensions of Partial Acyclic Forests -/

def isRootedTree {n : Nat} (p : Fin n → Fin n) : Bool :=
  (finList n).any (fun i => isTreeOn (fun _ => true) i p)

theorem isTreeOn_unique_root {r : Nat} {mask : Fin r → Bool} {i₁ i₂ : Fin r} {p : Fin r → Fin r}
    (ht₁ : isTreeOn mask i₁ p = true) (ht₂ : isTreeOn mask i₂ p = true)
    (hm₁ : mask i₁ = true) (_hm₂ : mask i₂ = true) : i₁ = i₂ := by
  have hpi₁ : p i₁ = i₁ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ht₁).1
  have hfix : iterate p r i₁ = i₁ := iterate_fixed hpi₁ r
  have hall₂ := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp ht₂).2
  have hspec := hall₂ i₁
  by_cases heq : i₁ = i₂
  · exact heq
  · simp only [hm₁, ite_true, heq, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hspec
    rw [hfix] at hspec
    exact hspec.2

theorem countRootedTrees_eq_sum_roots {n : Nat} (hn : 0 < n) (allowed : Fin n → List (Fin n))
    (P : (Fin n → Fin n) → Bool) :
    sumMapsGen n n hn allowed (fun p => if isRootedTree p && P p then 1 else 0) =
      sumList (finList n) (fun i =>
        sumMapsGen n n hn allowed (fun p => if isTreeOn (fun _ => true) i p && P p then 1 else 0)) := by
  have hswap2 : sumList (finList n) (fun i =>
      sumMapsGen n n hn allowed (fun p => if isTreeOn (fun _ => true) i p && P p then 1 else 0)) =
      sumMapsGen n n hn allowed (fun p =>
        sumList (finList n) (fun i => if isTreeOn (fun _ => true) i p && P p then 1 else 0)) := by
    let l := finList n
    change sumList l _ = sumMapsGen n n hn allowed (fun p => sumList l _)
    induction l with
    | nil =>
      simp only [sumList_nil]
      symm
      exact sumMapsAux_zero n (Nat.le_refl n) _ _
    | cons x xs ih =>
      simp only [sumList_cons]
      rw [ih, ← sumMapsGen_add]
  rw [hswap2]
  apply sumMapsGen_congr hn
  intro p _
  by_cases hP : P p = true
  · simp only [hP, Bool.and_true]
    by_cases htree : isRootedTree p = true
    · simp only [htree, ite_true]
      unfold isRootedTree at htree
      rw [List.any_eq_true] at htree
      obtain ⟨i₀, _, hi₀⟩ := htree
      have huniq : ∀ i ∈ finList n,
          (if isTreeOn (fun _ => true) i p = true then 1 else 0) = (if i = i₀ then 1 else 0) := by
        intro i _
        by_cases heq : i = i₀
        · subst heq; simp [hi₀]
        · have hf : isTreeOn (fun _ => true) i p = false := by
            cases hc : isTreeOn (fun _ => true) i p with
            | false => rfl
            | true => exact absurd (isTreeOn_unique_root hc hi₀ rfl rfl) heq
          simp [heq, hf]
      rw [sumList_congr (finList n) _ _ huniq]
      exact (sumList_ite_eq_unique (finList n) (nodup_finList n) i₀ (mem_finList i₀) 1).symm
    · have htf : isRootedTree p = false := by cases hc : isRootedTree p <;> simp_all
      simp only [htf, Bool.false_eq_true, ite_false]
      have hz : sumList (finList n) (fun i => if isTreeOn (fun _ => true) i p = true then 1 else 0) =
          sumList (finList n) (fun _ => 0) := by
        apply sumList_congr; intro i _
        have hif : isTreeOn (fun _ => true) i p = false := by
          cases hc : isTreeOn (fun _ => true) i p with
          | false => rfl
          | true =>
            exfalso
            have ht : isRootedTree p = true := by
              unfold isRootedTree; rw [List.any_eq_true]; exact ⟨i, mem_finList i, hc⟩
            rw [ht] at htf; contradiction
        simp [hif]
      rw [hz, sumList_const, Nat.mul_zero]
  · have hPf : P p = false := by cases hc : P p <;> simp_all
    simp only [hPf, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [sumList_const, Nat.mul_zero]

theorem reaches_in_n_of_exists {n : Nat} (p : Fin n → Fin n) (i : Fin n) (hpi : p i = i)
    (hex : ∀ a : Fin n, ∃ T, iterate p T a = i) :
    ∀ a : Fin n, iterate p n a = i := by
  intro a
  by_cases hreach : iterate p n a = i
  · exact hreach
  · exfalso
    have hne_all : ∀ t ≤ n, iterate p t a ≠ i := by
      intro t ht heq
      exact hreach (iterate_ge_fixed hpi heq n ht)
    obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ := fin_pigeonhole (fun t : Fin (n + 1) => iterate p t.val a)
    have hcycle : ∀ m : Nat, ∃ s < t₂.val, iterate p m a = iterate p s a := by
      apply strong_nat_ind
      intro m ihm
      by_cases hm : m < t₂.val
      · exact ⟨m, hm, rfl⟩
      · have hdiff : m - (t₂.val - t₁.val) < m := by omega
        have s1 : m = (m - t₂.val) + t₂.val := by omega
        have s2 : m - (t₂.val - t₁.val) = (m - t₂.val) + t₁.val := by omega
        have heq : iterate p m a = iterate p (m - (t₂.val - t₁.val)) a := by
          calc iterate p m a
            _ = iterate p ((m - t₂.val) + t₂.val) a := by rw [← s1]
            _ = iterate p (m - t₂.val) (iterate p t₂.val a) := iterate_add p (m - t₂.val) t₂.val a
            _ = iterate p (m - t₂.val) (iterate p t₁.val a) := by rw [← ht_eq]
            _ = iterate p ((m - t₂.val) + t₁.val) a := (iterate_add p (m - t₂.val) t₁.val a).symm
            _ = iterate p (m - (t₂.val - t₁.val)) a := by rw [← s2]
        obtain ⟨s, hs_lt, hs_eq⟩ := ihm _ hdiff
        exact ⟨s, hs_lt, heq.trans hs_eq⟩
    obtain ⟨T, hT⟩ := hex a
    obtain ⟨s, hs_lt, hs_eq⟩ := hcycle T
    have ht2_le : t₂.val ≤ n := Nat.le_of_lt_succ t₂.isLt
    have hne := hne_all s (by omega)
    rw [hT] at hs_eq
    exact hne hs_eq.symm

def qStep {n : Nat} (q : Fin n → Option (Fin n)) (a : Fin n) : Fin n :=
  match q a with
  | some b => b
  | none => a

def qAcyclic {n : Nat} (q : Fin n → Option (Fin n)) : Prop :=
  ∀ a : Fin n, q (iterate (qStep q) n a) = none

def rootOf {n : Nat} (q : Fin n → Option (Fin n)) (a : Fin n) : Fin n :=
  iterate (qStep q) n a

theorem qStep_rootOf {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q) (a : Fin n) :
    qStep q (rootOf q a) = rootOf q a := by
  unfold rootOf
  dsimp [qStep]
  rw [hq a]

theorem q_rootOf {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q) (a : Fin n) :
    q (rootOf q a) = none := hq a

theorem rootOf_self {n : Nat} (q : Fin n → Option (Fin n)) {a : Fin n} (ha : q a = none) :
    rootOf q a = a := by
  unfold rootOf
  exact iterate_fixed (by simp [qStep, ha]) n

theorem rootOf_step {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q)
    {a b : Fin n} (hab : q a = some b) : rootOf q a = rootOf q b := by
  have h1 : iterate (qStep q) (n + 1) a = rootOf q a := by
    rw [iterate_succ]
    exact qStep_rootOf hq a
  rw [← h1]
  unfold rootOf
  simp [iterate, qStep, hab]

theorem q_reaches_rootOf {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q)
    {p : Fin n → Fin n} (hpq : ∀ c d : Fin n, q c = some d → p c = d) (a : Fin n) :
    ∃ t ≤ n, iterate p t a = rootOf q a ∧ ∀ s < t, ∃ d, q (iterate p s a) = some d := by
  have hex : ∃ t ≤ n, q (iterate (qStep q) t a) = none := ⟨n, Nat.le_refl n, hq a⟩
  have hmin : ∃ t₀ ≤ n, q (iterate (qStep q) t₀ a) = none ∧
      ∀ s < t₀, q (iterate (qStep q) s a) ≠ none := by
    have haux : ∀ k : Nat, k ≤ n → q (iterate (qStep q) k a) = none →
        ∃ t₀ ≤ k, q (iterate (qStep q) t₀ a) = none ∧ ∀ s < t₀, q (iterate (qStep q) s a) ≠ none := by
      refine strong_nat_ind (P := fun k => k ≤ n → q (iterate (qStep q) k a) = none →
        ∃ t₀ ≤ k, q (iterate (qStep q) t₀ a) = none ∧ ∀ s < t₀, q (iterate (qStep q) s a) ≠ none) ?_
      intro k ih hk hqk
      by_cases hprev : ∀ s < k, q (iterate (qStep q) s a) ≠ none
      · exact ⟨k, Nat.le_refl k, hqk, hprev⟩
      · have hex_s : ∃ s < k, q (iterate (qStep q) s a) = none := by
          clear ih hqk
          induction k with
          | zero => exfalso; apply hprev; intro s hs; omega
          | succ k' ihk =>
            by_cases hqk' : q (iterate (qStep q) k' a) = none
            · exact ⟨k', Nat.lt_succ_self k', hqk'⟩
            · have hprev' : ¬ ∀ s < k', q (iterate (qStep q) s a) ≠ none := by
                intro h; apply hprev; intro s hs
                by_cases hsk : s = k'
                · subst hsk; exact hqk'
                · exact h s (by omega)
              obtain ⟨s, hs_lt, hs_eq⟩ := ihk (by omega) hprev'
              exact ⟨s, by omega, hs_eq⟩
        obtain ⟨s, hs_lt, hs_eq⟩ := hex_s
        obtain ⟨t₀, ht₀_le, ht₀_eq, ht₀_prev⟩ := ih s hs_lt (by omega) hs_eq
        exact ⟨t₀, by omega, ht₀_eq, ht₀_prev⟩
    exact haux n (Nat.le_refl n) (hq a)
  obtain ⟨t₀, ht₀_le, ht₀_none, ht₀_prev⟩ := hmin
  have heq_iter : ∀ s ≤ t₀, iterate p s a = iterate (qStep q) s a := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ihs =>
      have hs' := ihs (by omega)
      rw [iterate_succ, iterate_succ, hs']
      have hne := ht₀_prev s (by omega)
      cases hc : q (iterate (qStep q) s a) with
      | none => exact absurd hc hne
      | some d => simp [qStep, hc, hpq _ _ hc]
  have hfix : iterate (qStep q) n a = iterate (qStep q) t₀ a :=
    iterate_ge_fixed (by simp [qStep, ht₀_none]) rfl n ht₀_le
  refine ⟨t₀, ht₀_le, (heq_iter t₀ (Nat.le_refl t₀)).trans hfix.symm, fun s hs => ?_⟩
  rw [heq_iter s (by omega)]
  have hne := ht₀_prev s hs
  cases hc : q (iterate (qStep q) s a) with
  | none => exact absurd hc hne
  | some d => exact ⟨d, rfl⟩

structure ValidTreeState (n : Nat) (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n)) : Prop where
  acyclic : qAcyclic q
  live_edges_ok : ∀ a b : Fin n, q a = some b → dead a = false ∧ dead b = false
  allowed_live_some : ∀ a b : Fin n, dead a = false → q a = some b → allowed_T a = [b]
  allowed_live_none : ∀ a : Fin n, dead a = false → q a = none → allowed_T a = finList n
  allowed_dead_nodup : ∀ a : Fin n, dead a = true → (allowed_T a).Nodup
  allowed_dead_closed : ∀ a v : Fin n, dead a = true → v ∈ allowed_T a → dead v = true
  dead_empty_of_none : root_opt = none → ∀ a : Fin n, dead a = false
  root_of_some : ∀ r₀ : Fin n, root_opt = some r₀ →
    dead r₀ = true ∧
    allowed_T r₀ = [r₀] ∧
    ∀ p : Fin n → Fin n, (∀ a : Fin n, dead a = true → p a ∈ allowed_T a) →
      ∀ a : Fin n, dead a = true → iterate p n a = r₀

def treeMask {n : Nat} (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (root_opt : Option (Fin n)) (u : Fin n) : Bool :=
  match root_opt with
  | none => decide (q u = none)
  | some r₀ => decide (u = r₀) || (!dead u && decide (q u = none))

def compRootOf {n : Nat} (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (root_opt : Option (Fin n)) (a : Fin n) : Fin n :=
  match root_opt with
  | none => rootOf q a
  | some r₀ => if dead a then r₀ else rootOf q a

def treeExtTarget (n r deadProd D : Nat) : Option (Fin n) → Nat
  | none => n ^ (r - 1)
  | some _ => if r = 0 then deadProd else deadProd * D * n ^ (r - 1)

theorem treeExtCount_root {n : Nat} (hn : 0 < n) (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n))
    (hv : ValidTreeState n q dead allowed_T root_opt) :
    let deadProd := prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1)
    let r := countTrue (fun u => !dead u && decide (q u = none))
    sumMapsGen n n hn allowed_T (fun p => if isRootedTree p then 1 else 0) =
      treeExtTarget n r deadProd (countTrue dead) root_opt := by
  intro deadProd r
  let mask : Fin n → Bool := treeMask q dead root_opt
  let compRoot : Fin n → Fin n := compRootOf q dead root_opt
  let wt : Fin n → Nat := fun u => sumList (finList n) (fun a => if compRoot a = u then 1 else 0)
  have hdead_rootOf : ∀ a : Fin n, dead a = false → dead (rootOf q a) = false := by
    intro a ha
    have hstep : ∀ t : Nat, dead (iterate (qStep q) t a) = false := by
      intro t
      induction t with
      | zero => exact ha
      | succ t iht =>
        rw [iterate_succ]
        dsimp [qStep]
        cases hc : q (iterate (qStep q) t a) with
        | none => exact iht
        | some b => exact (hv.live_edges_ok _ _ hc).2
    exact hstep n
  have hmask_comp : ∀ a : Fin n, mask (compRoot a) = true := by
    intro a
    cases hro : root_opt with
    | none =>
      dsimp [mask, compRoot, treeMask, compRootOf]
      rw [hro]
      simp [q_rootOf hv.acyclic a]
    | some r₀ =>
      dsimp [mask, compRoot, treeMask, compRootOf]
      rw [hro]
      by_cases hda : dead a = true
      · simp [hda]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        simp [hdaf, hdead_rootOf a hdaf, q_rootOf hv.acyclic a]
  have hwt_sum : sumList (finList n) (fun u => if mask u then wt u else 0) = n := by
    have h1 : sumList (finList n) (fun u => if mask u then wt u else 0) =
        sumList (finList n) wt := by
      apply sumList_congr; intro u _
      by_cases hmu : mask u = true
      · simp [hmu]
      · have hmuf : mask u = false := by cases hc : mask u <;> simp_all
        simp only [hmuf, Bool.false_eq_true, ite_false]
        symm
        unfold wt
        have hz : sumList (finList n) (fun a => if compRoot a = u then 1 else 0) =
            sumList (finList n) (fun _ => 0) := by
          apply sumList_congr; intro a _
          have hne : compRoot a ≠ u := by intro h; rw [← h, hmask_comp a] at hmuf; contradiction
          simp [hne]
        rw [hz, sumList_const, Nat.mul_zero]
    rw [h1]
    unfold wt
    rw [sumList_comm]
    have h2 : sumList (finList n) (fun a => sumList (finList n) (fun u => if compRoot a = u then 1 else 0)) =
        sumList (finList n) (fun _ => 1) := by
      apply sumList_congr; intro a _
      have heq : sumList (finList n) (fun u => if compRoot a = u then 1 else 0) =
          sumList (finList n) (fun u => if u = compRoot a then 1 else 0) := by
        apply sumList_congr; intro u _; by_cases h : u = compRoot a <;> simp [h, eq_comm]
      rw [heq]
      exact sumList_ite_eq_unique (finList n) (nodup_finList n) (compRoot a) (mem_finList (compRoot a)) 1
    rw [h2, sumList_const, length_finList, Nat.mul_one]
  -- Core bijection lemma for fixed root `i`
  have hfixed_root : ∀ i : Fin n, mask i = true →
      (∀ r₀ : Fin n, root_opt = some r₀ → i = r₀) →
      sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
        sumMapsGen n n hn (fun _ => finList n) (fun g =>
          if isTreeOn mask i g then
            prodList (finList n) (fun a =>
              if mask a && decide (a ≠ i) then wt (g a) else if a = i then 1 else (allowed_T a).length)
          else 0) := by
    intro i hmi hroot_cond
    let contract : (Fin n → Fin n) → (Fin n → Fin n) := fun p a =>
      if mask a && decide (a ≠ i) then compRoot (p a) else a
    have heq_part : sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
        sumMapsGen n n hn allowed_T (fun p =>
          sumMapsGen n n hn (fun _ => finList n) (fun g =>
            if isTreeOn (fun _ => true) i p && (finList n).all (fun a => decide (g a = contract p a)) then 1 else 0)) := by
      apply sumMapsGen_congr hn
      intro p _
      by_cases htp : isTreeOn (fun _ => true) i p = true
      · simp only [htp, ite_true, Bool.true_and]
        symm
        exact sumMapsGen_unique hn (fun _ => finList n) (fun _ => nodup_finList n)
          (contract p) (fun _ => mem_finList _) 1
      · have htpf : isTreeOn (fun _ => true) i p = false := by
          cases hc : isTreeOn (fun _ => true) i p <;> simp_all
        simp only [htpf, Bool.false_eq_true, ite_false, Bool.false_and]
        symm
        exact sumMapsAux_zero n (Nat.le_refl n) _ _
    rw [heq_part, sumMapsGen_comm hn hn]
    apply sumMapsGen_congr hn
    intro g _
    by_cases htg : isTreeOn mask i g = true
    · simp only [htg, ite_true]
      -- Equivalence between `isTreeOn (fun _ => true) i p && all (g = contract p)` and fiber membership!
      have hp_eq : ∀ p : Fin n → Fin n, (∀ a : Fin n, p a ∈ allowed_T a) →
          (isTreeOn (fun _ => true) i p && (finList n).all (fun a => decide (g a = contract p a))) =
          (decide (p i = i) && (finList n).all (fun a =>
            if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true)) := by
        intro p hp_mem
        have hpq : ∀ c d : Fin n, q c = some d → p c = d := by
          intro c d hcd
          have hdc : dead c = false := (hv.live_edges_ok c d hcd).1
          have hmem := hp_mem c
          rw [hv.allowed_live_some c d hdc hcd, List.mem_singleton] at hmem
          exact hmem
        have hp_dead : ∀ a : Fin n, dead a = true → p a ∈ allowed_T a := fun a _ => hp_mem a
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, Bool.and_eq_true, all_finList_iff, all_finList_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨htree_p, hcont⟩
          have hpi : p i = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp htree_p).1
          refine ⟨hpi, fun a => ?_⟩
          by_cases hcond : (mask a && decide (a ≠ i)) = true
          · simp only [hcond, ite_true, decide_eq_true_eq]
            have hca := of_decide_eq_true (hcont a)
            dsimp [contract] at hca
            simp only [hcond, ite_true] at hca
            exact hca.symm
          · have hcf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
            simp only [hcf, Bool.false_eq_true, ite_false]
        · rintro ⟨hpi, hfib⟩
          have hcont : ∀ a : Fin n, decide (g a = contract p a) = true := by
            intro a
            rw [decide_eq_true_eq]
            dsimp [contract]
            by_cases hcond : (mask a && decide (a ≠ i)) = true
            · simp only [hcond, ite_true]
              have this := hfib a
              simp only [hcond, ite_true, decide_eq_true_eq] at this
              exact this.symm
            · have hcf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
              simp only [hcf, Bool.false_eq_true, ite_false]
              by_cases hai : a = i
              · subst hai; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp htg).1
              · have hmaf : mask a = false := by
                  cases hc : mask a with
                  | false => rfl
                  | true =>
                    have hne_d : decide (a ≠ i) = true := decide_eq_true hai
                    simp [hc, hne_d] at hcf
                have hspec := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp htg).2 a
                simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hspec
                exact hspec
          have hreach_all : ∀ a : Fin n, ∃ T, iterate p T a = i := by
            -- First prove every `u` with `mask u = true` reaches `i` via `iterate g t u = i`
            have hreach_mask : ∀ t : Nat, ∀ u : Fin n, mask u = true → iterate g t u = i →
                ∃ T, iterate p T u = i := by
              intro t
              induction t with
              | zero =>
                intro u _ hu
                exact ⟨0, hu⟩
              | succ t iht =>
                intro u hmu hu
                by_cases hui : u = i
                · subst hui; exact ⟨0, rfl⟩
                · have hu_cond : (mask u && decide (u ≠ i)) = true := by simp [hmu, decide_eq_true hui]
                  have hcu : compRoot (p u) = g u := by
                    have h := (of_decide_eq_true (hcont u)).symm
                    dsimp [contract] at h
                    simp only [hu_cond, ite_true] at h
                    exact h
                  have hmu' : mask (g u) = true := hcu ▸ hmask_comp (p u)
                  have hu' : iterate g t (g u) = i := hu
                  obtain ⟨T', hT'⟩ := iht (g u) hmu' hu'
                  -- Show `u` reaches `g u` in `≥ 1` steps of `p`
                  have hstep_u : ∃ T1, iterate p T1 (p u) = g u := by
                    cases hro : root_opt with
                    | none =>
                      have hg_ro : g u = rootOf q (p u) := by
                        rw [← hcu]; dsimp [compRoot, compRootOf]; rw [hro]
                      obtain ⟨t₀, _, ht₀, _⟩ := q_reaches_rootOf hv.acyclic hpq (p u)
                      exact ⟨t₀, ht₀.trans hg_ro.symm⟩
                    | some r₀ =>
                      have hspec := hv.root_of_some r₀ hro
                      have hir : i = r₀ := hroot_cond r₀ hro
                      subst hir
                      by_cases hdpu : dead (p u) = true
                      · have hg_r0 : g u = i := by
                          rw [← hcu]; dsimp [compRoot, compRootOf]; rw [hro]; simp [hdpu]
                        rw [hg_r0]
                        exact ⟨n, hspec.2.2 p hp_dead (p u) hdpu⟩
                      · have hdpuf : dead (p u) = false := by cases hc : dead (p u) <;> simp_all
                        have hg_ro : g u = rootOf q (p u) := by
                          rw [← hcu]; dsimp [compRoot, compRootOf]; rw [hro]; simp [hdpuf]
                        obtain ⟨t₀, _, ht₀, _⟩ := q_reaches_rootOf hv.acyclic hpq (p u)
                        exact ⟨t₀, ht₀.trans hg_ro.symm⟩
                  obtain ⟨T1, hT1⟩ := hstep_u
                  refine ⟨T' + (T1 + 1), ?_⟩
                  rw [iterate_add, iterate_add]
                  change iterate p T' (iterate p T1 (p u)) = i
                  rw [hT1, hT']
            intro a
            cases hro : root_opt with
            | none =>
              obtain ⟨t₀, _, ht₀, _⟩ := q_reaches_rootOf hv.acyclic hpq a
              have hmu : mask (rootOf q a) = true := by
                dsimp [mask, treeMask]; rw [hro]; simp [q_rootOf hv.acyclic a]
              have hgn : iterate g n (rootOf q a) = i := by
                by_cases hri : rootOf q a = i
                · rw [hri]; exact iterate_fixed (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp htg).1) n
                · have hspec := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp htg).2 (rootOf q a)
                  simp only [hmu, ite_true, hri, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hspec
                  exact hspec.2
              obtain ⟨T', hT'⟩ := hreach_mask n (rootOf q a) hmu hgn
              exact ⟨T' + t₀, by rw [iterate_add, ht₀, hT']⟩
            | some r₀ =>
              have hspec := hv.root_of_some r₀ hro
              have hir : i = r₀ := hroot_cond r₀ hro
              subst hir
              by_cases hda : dead a = true
              · exact ⟨n, hspec.2.2 p hp_dead a hda⟩
              · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
                obtain ⟨t₀, _, ht₀, _⟩ := q_reaches_rootOf hv.acyclic hpq a
                have hmu : mask (rootOf q a) = true := by
                  dsimp [mask, treeMask]; rw [hro]; simp [hdead_rootOf a hdaf, q_rootOf hv.acyclic a]
                have hgn : iterate g n (rootOf q a) = i := by
                  by_cases hri : rootOf q a = i
                  · rw [hri]; exact iterate_fixed (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp htg).1) n
                  · have hsg := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp htg).2 (rootOf q a)
                    simp only [hmu, ite_true, hri, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hsg
                    exact hsg.2
                obtain ⟨T', hT'⟩ := hreach_mask n (rootOf q a) hmu hgn
                exact ⟨T' + t₀, by rw [iterate_add, ht₀, hT']⟩
          have htree_p : isTreeOn (fun _ => true) i p = true := by
            simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
            refine ⟨hpi, fun a => ?_⟩
            by_cases hai : a = i
            · simp [hai]
            · simp only [hai, ite_true, ite_false, Bool.true_and, decide_eq_true_eq]
              exact reaches_in_n_of_exists p i hpi hreach_all a
          exact ⟨htree_p, hcont⟩
      have heq_fib : sumMapsGen n n hn allowed_T (fun p =>
          if isTreeOn (fun _ => true) i p && (finList n).all (fun a => decide (g a = contract p a)) then 1 else 0) =
          sumMapsGen n n hn (fun a =>
            if mask a && decide (a ≠ i) then (finList n).filter (fun v => decide (compRoot v = g a))
            else if a = i then [i]
            else allowed_T a) (fun _ => 1) := by
        let allowed_c : Fin n → List (Fin n) := fun a =>
          if mask a && decide (a ≠ i) then (finList n).filter (fun v => decide (compRoot v = g a))
          else if a = i then [i]
          else allowed_T a
        have hsub : sumMapsGen n n hn allowed_T (fun p =>
            if decide (p i = i) && (finList n).all (fun a =>
              if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true) then 1 else 0) =
            sumMapsGen n n hn allowed_c (fun _ => 1) := by
          -- Both equal `prodList (finList n) (fun a => (allowed_c a).length)`!
          have hlhs_prod : sumMapsGen n n hn allowed_T (fun p =>
              prodList (finList n) (fun a =>
                if mask a && decide (a ≠ i) then (if compRoot (p a) = g a then 1 else 0)
                else if a = i then (if p a = i then 1 else 0)
                else 1)) =
              sumMapsGen n n hn allowed_T (fun p =>
                if decide (p i = i) && (finList n).all (fun a =>
                  if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true) then 1 else 0) := by
            apply sumMapsGen_congr hn
            intro p _
            by_cases hcond : (decide (p i = i) && (finList n).all (fun a =>
                if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true)) = true
            · simp only [hcond, ite_true]
              have hp_pair := Bool.and_eq_true _ _ |>.mp hcond
              have hpi : p i = i := of_decide_eq_true hp_pair.1
              have hall := (all_finList_iff _).mp hp_pair.2
              have h1 : prodList (finList n) (fun a =>
                  if mask a && decide (a ≠ i) then (if compRoot (p a) = g a then 1 else 0)
                  else if a = i then (if p a = i then 1 else 0) else 1) =
                  prodList (finList n) (fun _ => 1) := by
                apply prodList_congr; intro a _
                by_cases hm : (mask a && decide (a ≠ i)) = true
                · have ha := hall a
                  simp only [hm, ite_true, decide_eq_true_eq] at ha
                  simp only [hm, ha, ite_true]
                · have hmf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
                  simp only [hmf, Bool.false_eq_true, ite_false]
                  by_cases hai : a = i
                  · subst hai; simp [hpi]
                  · simp [hai]
              rw [h1, prodList_const, Nat.one_pow]
            · have hcf : (decide (p i = i) && (finList n).all (fun a =>
                  if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true)) = false := by
                cases hc : decide (p i = i) && (finList n).all (fun a =>
                  if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true) with
                | false => rfl
                | true => exact absurd hc hcond
              simp only [hcf, Bool.false_eq_true, ite_false]
              have hzero_prod : ∀ (l : List (Fin n)) (f : Fin n → Nat),
                  (∃ a ∈ l, f a = 0) → prodList l f = 0 := by
                intro l f ⟨a, ha, hfa⟩
                induction l with
                | nil => simp at ha
                | cons x xs ih =>
                  simp only [prodList_cons, List.mem_cons] at ha ⊢
                  cases ha with
                  | inl h => subst h; rw [hfa, Nat.zero_mul]
                  | inr h => rw [ih h, Nat.mul_zero]
              apply hzero_prod (finList n)
              by_cases hpi : p i = i
              · have hallf : (finList n).all (fun a =>
                    if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true) = false := by
                  rw [hpi] at hcf; simp only [decide_true, Bool.true_and] at hcf; exact hcf
                have hex : ∃ a : Fin n, (mask a && decide (a ≠ i)) = true ∧ compRoot (p a) ≠ g a := by
                  by_cases h : ∃ a : Fin n, (mask a && decide (a ≠ i)) = true ∧ compRoot (p a) ≠ g a
                  · exact h
                  · exfalso
                    have hallt : (finList n).all (fun a =>
                        if mask a && decide (a ≠ i) then decide (compRoot (p a) = g a) else true) = true := by
                      rw [all_finList_iff]; intro a
                      by_cases hm : (mask a && decide (a ≠ i)) = true
                      · simp only [hm, ite_true, decide_eq_true_eq]
                        by_cases heq : compRoot (p a) = g a
                        · exact heq
                        · exact absurd ⟨a, hm, heq⟩ h
                      · have hmf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
                        simp only [hmf, Bool.false_eq_true, ite_false]
                    rw [hallt] at hallf; contradiction
                obtain ⟨a, hma, hne⟩ := hex
                exact ⟨a, mem_finList a, by simp only [hma, ite_true, hne, ite_false]⟩
              · refine ⟨i, mem_finList i, ?_⟩
                have hmf : (mask i && decide (i ≠ i)) = false := by simp
                simp only [hmf, Bool.false_eq_true, ite_false, ite_true, hpi]
          have hp1 := sumMapsGen_prod hn allowed_T (fun a v =>
            if mask a && decide (a ≠ i) then (if compRoot v = g a then 1 else 0)
            else if a = i then (if v = i then 1 else 0) else 1)
          have hp2 := sumMapsGen_prod hn allowed_c (fun _ _ => 1)
          have hconst1 : (fun _ : Fin n → Fin n => prodList (finList n) (fun _ => 1)) = (fun _ => 1) := by
            funext _; rw [prodList_const, Nat.one_pow]
          rw [hconst1] at hp2
          rw [← hlhs_prod, hp1, hp2]
          apply prodList_congr
          intro a _
          by_cases hm : (mask a && decide (a ≠ i)) = true
          · simp only [hm, ite_true, allowed_c]
            have ha_free : allowed_T a = finList n := by
              have hma : mask a = true := (Bool.and_eq_true _ _ |>.mp hm).1
              have hne : a ≠ i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hm).2
              cases hro : root_opt with
              | none =>
                have hda : dead a = false := hv.dead_empty_of_none hro a
                exact hv.allowed_live_none a hda (by dsimp [mask, treeMask] at hma; rw [hro] at hma; exact of_decide_eq_true hma)
              | some r₀ =>
                have hir := hroot_cond r₀ hro
                have hne_r0 : a ≠ r₀ := hir ▸ hne
                dsimp [mask, treeMask] at hma; rw [hro] at hma
                simp only [hne_r0, decide_false, Bool.false_or] at hma
                have hpair := Bool.and_eq_true _ _ |>.mp hma
                have hda : dead a = false := by cases hc : dead a <;> simp_all
                exact hv.allowed_live_none a hda (of_decide_eq_true hpair.2)
            rw [ha_free]
            clear hroot_cond htg heq_part hlhs_prod ha_free hm
            induction (finList n) with
            | nil => simp
            | cons v vs ih =>
              simp only [List.filter_cons, sumList_cons]
              by_cases hcv : compRoot v = g a
              · simp [hcv, ih]
              · simp [hcv, ih]
          · have hmf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
            simp only [hmf, Bool.false_eq_true, ite_false, allowed_c]
            by_cases hai : a = i
            · subst hai
              simp only [ite_true, sumList_cons, sumList_nil, Nat.add_zero]
              have hi_mem : a ∈ allowed_T a := by
                cases hro : root_opt with
                | none =>
                  have hda : dead a = false := hv.dead_empty_of_none hro a
                  have hqa : q a = none := by dsimp [mask, treeMask] at hmi; rw [hro] at hmi; exact of_decide_eq_true hmi
                  rw [hv.allowed_live_none a hda hqa]
                  exact mem_finList a
                | some r₀ =>
                  have hspec := hv.root_of_some r₀ hro
                  have hir := hroot_cond r₀ hro
                  subst hir
                  rw [hspec.2.1]
                  simp
              have hi_nd : (allowed_T a).Nodup := by
                cases hro : root_opt with
                | none =>
                  have hda : dead a = false := hv.dead_empty_of_none hro a
                  have hqa : q a = none := by dsimp [mask, treeMask] at hmi; rw [hro] at hmi; exact of_decide_eq_true hmi
                  rw [hv.allowed_live_none a hda hqa]
                  exact nodup_finList n
                | some r₀ =>
                  have hspec := hv.root_of_some r₀ hro
                  have hir := hroot_cond r₀ hro
                  subst hir
                  rw [hspec.2.1]
                  simp
              exact sumList_ite_eq_unique (allowed_T a) hi_nd a hi_mem 1
            · simp only [hai, ite_false]
        rw [sumMapsGen_congr hn allowed_T _ _ (fun p hp => by rw [hp_eq p hp])]
        exact hsub
      have hp3 := sumMapsGen_prod hn (fun a =>
        if mask a && decide (a ≠ i) then (finList n).filter (fun v => decide (compRoot v = g a))
        else if a = i then [i]
        else allowed_T a) (fun _ _ => 1)
      have hconst1 : (fun _ : Fin n → Fin n => prodList (finList n) (fun _ => 1)) = (fun _ => 1) := by
        funext _; rw [prodList_const, Nat.one_pow]
      rw [hconst1] at hp3
      rw [heq_fib, hp3]
      apply prodList_congr
      intro a _
      by_cases hm : (mask a && decide (a ≠ i)) = true
      · simp only [hm, ite_true]
        rw [sumList_const, Nat.mul_one]
        unfold wt
        clear hroot_cond htg heq_part heq_fib hm
        induction (finList n) with
        | nil => simp
        | cons v vs ih =>
          simp only [List.filter_cons, sumList_cons]
          by_cases hcv : compRoot v = g a
          · simp [hcv, ih]; omega
          · simp [hcv, ih]
      · have hmf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
        simp only [hmf, Bool.false_eq_true, ite_false]
        by_cases hai : a = i
        · subst hai; simp
        · simp only [hai, ite_false]
          rw [sumList_const, Nat.mul_one]
    · have htgf : isTreeOn mask i g = false := by cases hc : isTreeOn mask i g <;> simp_all
      simp only [htgf, Bool.false_eq_true, ite_false]
      have hzero : sumMapsGen n n hn allowed_T (fun p =>
          if isTreeOn (fun _ => true) i p && (finList n).all (fun a => decide (g a = contract p a)) then 1 else 0) =
          sumMapsGen n n hn allowed_T (fun _ => 0) := by
        apply sumMapsGen_congr hn
        intro p hp_mem
        cases hc : isTreeOn (fun _ => true) i p && (finList n).all (fun a => decide (g a = contract p a)) with
        | false => rfl
        | true =>
          exfalso
          have hpair := Bool.and_eq_true _ _ |>.mp hc
          have htree_p := hpair.1
          have hcont : ∀ a, contract p a = g a := fun a =>
            (of_decide_eq_true ((all_finList_iff _).mp hpair.2 a)).symm
          have hpq : ∀ c d : Fin n, q c = some d → p c = d := by
            intro c d hcd
            have hdc : dead c = false := (hv.live_edges_ok c d hcd).1
            have hmem := hp_mem c
            rw [hv.allowed_live_some c d hdc hcd, List.mem_singleton] at hmem
            exact hmem
          have htg_true : isTreeOn mask i g = true := by
            simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
            refine ⟨by rw [← hcont i]; dsimp [contract]; simp, fun a => ?_⟩
            by_cases hma : mask a = true
            · simp only [hma, ite_true]
              by_cases hai : a = i
              · simp [hai]
              · simp only [hai, ite_false, Bool.and_eq_true, decide_eq_true_eq]
                have hga_eq : g a = compRoot (p a) := by
                  rw [← hcont a]; dsimp [contract]; simp [hma, hai]
                refine ⟨hga_eq ▸ hmask_comp (p a), ?_⟩
                -- If `iterate g n a ≠ i`, then `g` cycles inside `mask \ {i}`, hence `p` cycles avoiding `i`, contradiction!
                by_cases hreach : iterate g n a = i
                · exact hreach
                · exfalso
                  have hpi : p i = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp htree_p).1
                  have hp_reach : ∀ b, iterate p n b = i := by
                    intro b
                    by_cases hbi : b = i
                    · subst hbi; exact iterate_fixed hpi n
                    · have hspec := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp htree_p).2 b
                      simp only [hbi, ite_true, ite_false, Bool.true_and, decide_eq_true_eq] at hspec
                      exact hspec
                  have hgi : g i = i := by rw [← hcont i]; dsimp [contract]; simp
                  have hne_all : ∀ t ≤ n, iterate g t a ≠ i := fun t ht heq =>
                    hreach (iterate_ge_fixed hgi heq n ht)
                  have hstay_g : ∀ t, mask (iterate g t a) = true := by
                    intro t
                    induction t with
                    | zero => exact hma
                    | succ t iht =>
                      rw [iterate_succ]
                      by_cases hti : iterate g t a = i
                      · rw [hti, hgi]; exact hmi
                      · have hcond : (mask (iterate g t a) && decide (iterate g t a ≠ i)) = true := by
                          simp [iht, decide_eq_true hti]
                        have hceq := hcont (iterate g t a)
                        dsimp [contract] at hceq
                        simp only [hcond, ite_true] at hceq
                        rw [← hceq]
                        exact hmask_comp _
                  obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ := fin_pigeonhole (fun t : Fin (n + 1) => iterate g t.val a)
                  let v₀ := iterate g t₁.val a
                  have hv₀_m : mask v₀ = true := hstay_g t₁.val
                  have hv₀_ne : v₀ ≠ i := hne_all t₁.val (Nat.le_of_lt_succ t₁.isLt)
                  -- Every `v` with `mask v = true` and `v ≠ i` and `g v ≠ i` reaches `g v` in `≥ 1` steps of `p` avoiding `i`!
                  have hstep_avoid : ∀ v : Fin n, mask v = true → v ≠ i → g v ≠ i →
                      ∃ T ≥ 1, iterate p T v = g v ∧ ∀ s ≤ T, iterate p s v ≠ i := by
                    intro v hmv hvi hgvi
                    have hgv_eq : g v = compRoot (p v) := by
                      rw [← hcont v]; dsimp [contract]; simp [hmv, hvi]
                    cases hro : root_opt with
                    | none =>
                      have hgv_ro : g v = rootOf q (p v) := by
                        rw [hgv_eq]; dsimp [compRoot, compRootOf]; rw [hro]
                      obtain ⟨t₀, _, ht₀_eq, ht₀_q⟩ := q_reaches_rootOf hv.acyclic hpq (p v)
                      refine ⟨t₀ + 1, by omega, ?_, fun s hs => ?_⟩
                      · change iterate p t₀ (p v) = g v; exact ht₀_eq.trans hgv_ro.symm
                      · cases s with
                        | zero => exact hvi
                        | succ s' =>
                          change iterate p s' (p v) ≠ i
                          intro hsi
                          have hs_le : s' ≤ t₀ := by omega
                          by_cases hs_lt : s' < t₀
                          · obtain ⟨d, hd⟩ := ht₀_q s' hs_lt
                            rw [hsi] at hd
                            have hqi : q i = none := by
                              dsimp [mask, treeMask] at hmi; rw [hro] at hmi; exact of_decide_eq_true hmi
                            rw [hqi] at hd; contradiction
                          · have hs_eq : s' = t₀ := by omega
                            rw [hs_eq, ht₀_eq, ← hgv_ro] at hsi
                            exact hgvi hsi
                    | some r₀ =>
                      have hspec := hv.root_of_some r₀ hro
                      have hir := hroot_cond r₀ hro
                      subst hir
                      have hdpv : dead (p v) = false := by
                        by_cases h : dead (p v) = true
                        · exfalso; apply hgvi; rw [hgv_eq]; dsimp [compRoot, compRootOf]; rw [hro]; simp [h]
                        · cases hc : dead (p v) <;> simp_all
                      have hgv_ro : g v = rootOf q (p v) := by
                        rw [hgv_eq]; dsimp [compRoot, compRootOf]; rw [hro]; simp [hdpv]
                      obtain ⟨t₀, _, ht₀_eq, ht₀_q⟩ := q_reaches_rootOf hv.acyclic hpq (p v)
                      refine ⟨t₀ + 1, by omega, ?_, fun s hs => ?_⟩
                      · change iterate p t₀ (p v) = g v; exact ht₀_eq.trans hgv_ro.symm
                      · cases s with
                        | zero => exact hvi
                        | succ s' =>
                          change iterate p s' (p v) ≠ i
                          intro hsi
                          have hs_le : s' ≤ t₀ := by omega
                          by_cases hs_lt : s' < t₀
                          · obtain ⟨d, hd⟩ := ht₀_q s' hs_lt
                            rw [hsi] at hd
                            have hdi := (hv.live_edges_ok _ _ hd).1
                            rw [hspec.1] at hdi; contradiction
                          · have hs_eq : s' = t₀ := by omega
                            rw [hs_eq, ht₀_eq, ← hgv_ro] at hsi
                            exact hgvi hsi
                  -- Build a non-trivial cycle of `p` from `v₀` back to `v₀` avoiding `i`!
                  have hpath : ∀ k : Nat, (∀ j ≤ k, iterate g (t₁.val + j) a ≠ i) →
                      ∃ T ≥ k, iterate p T v₀ = iterate g (t₁.val + k) a ∧ ∀ s ≤ T, iterate p s v₀ ≠ i := by
                    intro k
                    induction k with
                    | zero =>
                      intro hk
                      exact ⟨0, Nat.le_refl 0, rfl, fun s hs => by
                        have hzero_s : s = 0 := by omega
                        rw [hzero_s]
                        exact hk 0 (Nat.le_refl 0)⟩
                    | succ k ihk =>
                      intro hk
                      obtain ⟨T, hT_ge, hT_eq, hT_ne⟩ := ihk (fun j hj => hk j (by omega))
                      let vk := iterate g (t₁.val + k) a
                      have hvk_m : mask vk = true := hstay_g (t₁.val + k)
                      have hvk_ne : vk ≠ i := hk k (by omega)
                      have hgvk_ne : g vk ≠ i := by
                        have : g vk = iterate g (t₁.val + (k + 1)) a := by
                          dsimp [vk]; rw [← iterate_succ g]; rfl
                        rw [this]; exact hk (k + 1) (Nat.le_refl _)
                      obtain ⟨T1, hT1_ge, hT1_eq, hT1_ne⟩ := hstep_avoid vk hvk_m hvk_ne hgvk_ne
                      refine ⟨T1 + T, by omega, ?_, fun s hs => ?_⟩
                      · rw [iterate_add, hT_eq, hT1_eq]; dsimp [vk]; rw [← iterate_succ g]; rfl
                      · by_cases hsT : s ≤ T
                        · exact hT_ne s hsT
                        · have hs_eq : s = (s - T) + T := by omega
                          rw [hs_eq, iterate_add, hT_eq]
                          exact hT1_ne (s - T) (by omega)
                  have hne_seg : ∀ j ≤ t₂.val - t₁.val, iterate g (t₁.val + j) a ≠ i := by
                    intro j hj
                    have hle : t₁.val + j ≤ n := by have := t₂.isLt; omega
                    exact hne_all (t₁.val + j) hle
                  obtain ⟨K, hK_ge, hK_eq, hK_ne⟩ := hpath (t₂.val - t₁.val) hne_seg
                  have hK_pos : K ≥ 1 := by omega
                  have hK_loop : iterate p K v₀ = v₀ := by
                    rw [hK_eq]
                    have heq_t2 : t₁.val + (t₂.val - t₁.val) = t₂.val := by omega
                    rw [heq_t2]
                    exact ht_eq.symm
                  have hcycle_p : ∀ m : Nat, ∃ s < K, iterate p m v₀ = iterate p s v₀ := by
                    apply strong_nat_ind
                    intro m ihm
                    by_cases hm : m < K
                    · exact ⟨m, hm, rfl⟩
                    · have hdiff : m - K < m := by omega
                      have heq_m : iterate p m v₀ = iterate p (m - K) v₀ := by
                        have hs : m = (m - K) + K := by omega
                        calc iterate p m v₀
                          _ = iterate p ((m - K) + K) v₀ := by rw [← hs]
                          _ = iterate p (m - K) (iterate p K v₀) := iterate_add p (m - K) K v₀
                          _ = iterate p (m - K) v₀ := by rw [hK_loop]
                      obtain ⟨s, hs_lt, hs_eq⟩ := ihm _ hdiff
                      exact ⟨s, hs_lt, heq_m.trans hs_eq⟩
                  obtain ⟨s, hs_lt, hs_eq⟩ := hcycle_p n
                  rw [hp_reach v₀] at hs_eq
                  exact hK_ne s (by omega) hs_eq.symm
            · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
              simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq]
              rw [← hcont a]; dsimp [contract]; simp [hmaf]
          rw [htg_true] at htgf; contradiction
      rw [hzero]
      exact sumMapsAux_zero n (Nat.le_refl n) _ _
  -- Now finish `treeExtCount_root` by case-splitting on `root_opt` and applying `moon_weighted_tree_sum`!
  have hsplit := countRootedTrees_eq_sum_roots hn allowed_T (fun _ => true)
  simp only [Bool.and_true] at hsplit
  rw [hsplit]
  cases hro : root_opt with
  | none =>
    dsimp [treeExtTarget]
    have hcnt_mask : countTrue mask = r := by
      unfold countTrue r
      apply sumList_congr; intro u _
      have hdu : dead u = false := hv.dead_empty_of_none hro u
      have hm_eq : mask u = decide (q u = none) := by dsimp [mask, treeMask]; rw [hro]
      rw [hm_eq]; simp [hdu]
    have hr_ge1 : r ≥ 1 := by
      have h0 : Fin n := ⟨0, hn⟩
      have hm0 : mask (rootOf q h0) = true := by
        dsimp [mask, treeMask]; rw [hro]; simp [q_rootOf hv.acyclic h0]
      have hmem := sumList_mem_le (finList n) (fun u => if mask u then 1 else 0) (mem_finList (rootOf q h0))
      simp only [hm0, ite_true] at hmem
      change 1 ≤ countTrue mask at hmem
      omega
    by_cases hr1 : r = 1
    · rw [hr1, Nat.sub_self, Nat.pow_zero]
      -- Find unique root `u₀` with `mask u₀ = true`!
      have hex_u0 : ∃ u₀ : Fin n, mask u₀ = true := by
        have h0 : Fin n := ⟨0, hn⟩
        exact ⟨rootOf q h0, by dsimp [mask, treeMask]; rw [hro]; simp [q_rootOf hv.acyclic h0]⟩
      obtain ⟨u₀, hu₀⟩ := hex_u0
      have huniq_u : ∀ i : Fin n, mask i = true → i = u₀ := by
        intro i hi
        by_cases heq : i = u₀
        · exact heq
        · exfalso
          have hsub := sumList_update_add (finList n) (nodup_finList n) u₀ (mem_finList u₀)
            (fun x => if mask x then 1 else 0) (updateFun (fun x => if mask x then 1 else 0) u₀ 0)
            (fun x _ hne => updateFun_ne _ 0 hne)
          simp only [updateFun_self, hu₀, ite_true] at hsub
          have hmem_i := sumList_mem_le (finList n) (updateFun (fun x => if mask x then 1 else 0) u₀ 0) (mem_finList i)
          rw [updateFun_ne _ 0 heq] at hmem_i
          simp only [hi, ite_true] at hmem_i
          change _ + 1 = countTrue mask + 0 at hsub
          omega
      have hterms : ∀ i ∈ finList n,
          sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
          if i = u₀ then 1 else 0 := by
        intro i _
        by_cases hiu : i = u₀
        · subst hiu
          simp only [ite_true]
          rw [hfixed_root i hu₀ (fun _ h => by rw [hro] at h; contradiction)]
          have hsing : ∀ g : Fin n → Fin n,
              (if isTreeOn mask i g = true then
                prodList (finList n) (fun a => if mask a && decide (a ≠ i) then wt (g a) else if a = i then 1 else (allowed_T a).length)
              else 0) =
              if (finList n).all (fun a => decide (g a = a)) then 1 else 0 := by
            intro g
            by_cases hall_id : (finList n).all (fun a => decide (g a = a)) = true
            · have hgid : ∀ a, g a = a := fun a => of_decide_eq_true ((all_finList_iff _).mp hall_id a)
              have htg : isTreeOn mask i g = true := by
                simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
                refine ⟨hgid i, fun a => ?_⟩
                by_cases hma : mask a = true
                · have ha_eq := huniq_u a hma; subst ha_eq; simp [hma]
                · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
                  simp [hmaf, hgid a]
              simp only [hall_id, htg, ite_true]
              have hprod1 : prodList (finList n) (fun a =>
                  if mask a && decide (a ≠ i) then wt (g a) else if a = i then 1 else (allowed_T a).length) =
                  prodList (finList n) (fun _ => 1) := by
                apply prodList_congr; intro a _
                by_cases hai : a = i
                · subst hai; simp
                · have hmaf : mask a = false := by
                    cases hc : mask a with
                    | false => rfl
                    | true => exact absurd (huniq_u a hc) hai
                  have hda : dead a = false := hv.dead_empty_of_none hro a
                  have hqa_some : ∃ b, q a = some b := by
                    cases hqa : q a with
                    | none =>
                      exfalso
                      have hm_t : mask a = true := by dsimp [mask, treeMask]; rw [hro]; simp [hqa]
                      rw [hm_t] at hmaf; contradiction
                    | some b => exact ⟨b, rfl⟩
                  obtain ⟨b, hb⟩ := hqa_some
                  have hla := hv.allowed_live_some a b hda hb
                  simp [hmaf, hai, hla]
              rw [hprod1, prodList_const, Nat.one_pow]
            · have hall_f : (finList n).all (fun a => decide (g a = a)) = false := by
                cases hc : (finList n).all (fun a => decide (g a = a)) <;> simp_all
              have htgf : isTreeOn mask i g = false := by
                cases hc : isTreeOn mask i g with
                | false => rfl
                | true =>
                  exfalso
                  have htc := Bool.and_eq_true _ _ |>.mp hc
                  have hgi : g i = i := of_decide_eq_true htc.1
                  have hhall := (all_finList_iff _).mp htc.2
                  have hid : (finList n).all (fun a => decide (g a = a)) = true := by
                    rw [all_finList_iff]; intro a; rw [decide_eq_true_eq]
                    by_cases hma : mask a = true
                    · have ha_eq := huniq_u a hma; subst ha_eq; exact hgi
                    · have hmaf : mask a = false := by cases hcm : mask a <;> simp_all
                      have hsp := hhall a
                      simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hsp
                      exact hsp
                  rw [hid] at hall_f; contradiction
              simp [hall_f, htgf]
          rw [sumMapsGen_congr hn _ _ _ (fun g _ => hsing g)]
          exact sumMapsGen_unique hn (fun _ => finList n) (fun _ => nodup_finList n) (fun a => a) (fun a => mem_finList a) 1
        · simp only [hiu, ite_false]
          have hzero : sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
              sumMapsGen n n hn allowed_T (fun _ => 0) := by
            apply sumMapsGen_congr hn; intro p hp_mem
            cases hc : isTreeOn (fun _ => true) i p with
            | false => rfl
            | true =>
              exfalso
              have hpi : p i = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).1
              have hda : dead i = false := hv.dead_empty_of_none hro i
              cases hqi : q i with
              | none =>
                have hmi : mask i = true := by dsimp [mask, treeMask]; rw [hro]; simp [hqi]
                exact hiu (huniq_u i hmi)
              | some b =>
                have hmem := hp_mem i
                rw [hv.allowed_live_some i b hda hqi, List.mem_singleton] at hmem
                have hbi : b = i := hmem.symm.trans hpi
                rw [hbi] at hqi
                have hne : q (rootOf q i) = none := hv.acyclic i
                have hfix : iterate (qStep q) n i = i := iterate_fixed (by dsimp [qStep]; rw [hqi]) n
                change q (iterate (qStep q) n i) = none at hne
                rw [hfix, hqi] at hne; contradiction
          rw [hzero]
          exact sumMapsAux_zero n (Nat.le_refl n) _ _
      rw [sumList_congr (finList n) _ _ hterms]
      exact sumList_ite_eq_unique (finList n) (nodup_finList n) u₀ (mem_finList u₀) 1
    · -- Case `r ≥ 2`! Let `m := r - 2`, so `countTrue mask = m + 2`!
      have hm_eq : countTrue mask = (r - 2) + 2 := by omega
      have hterms : ∀ i ∈ finList n,
          sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
          if mask i then wt i * n ^ (r - 2) else 0 := by
        intro i _
        by_cases hmi : mask i = true
        · simp only [hmi, ite_true]
          rw [hfixed_root i hmi (fun _ h => by rw [hro] at h; contradiction)]
          have hlen1 : ∀ a : Fin n, mask a = false → (allowed_T a).length = 1 := by
            intro a hmaf
            have hda : dead a = false := hv.dead_empty_of_none hro a
            cases hqa : q a with
            | none =>
              exfalso
              have hm_t : mask a = true := by dsimp [mask, treeMask]; rw [hro]; simp [hqa]
              rw [hm_t] at hmaf; contradiction
            | some b => rw [hv.allowed_live_some a b hda hqa]; rfl
          have hprod_eq : ∀ g : Fin n → Fin n,
              (if isTreeOn mask i g = true then
                prodList (finList n) (fun a => if mask a && decide (a ≠ i) then wt (g a) else if a = i then 1 else (allowed_T a).length)
              else 0) =
              if isTreeOn mask i g = true then
                prodList (finList n) (fun b => wt b ^ indegOf mask i g b)
              else 0 := by
            intro g
            by_cases htg : isTreeOn mask i g = true
            · simp only [htg, ite_true]
              have h1 : prodList (finList n) (fun a =>
                  if mask a && decide (a ≠ i) then wt (g a) else if a = i then 1 else (allowed_T a).length) =
                  prodList (finList n) (fun a => if mask a && decide (a ≠ i) then wt (g a) else 1) := by
                apply prodList_congr; intro a _
                by_cases hm : (mask a && decide (a ≠ i)) = true
                · simp only [hm, ite_true]
                · have hmf : (mask a && decide (a ≠ i)) = false := by cases hc : mask a && decide (a ≠ i) <;> simp_all
                  simp only [hmf, Bool.false_eq_true, ite_false]
                  by_cases hai : a = i
                  · simp [hai]
                  · have hmaf : mask a = false := by
                      cases hc : mask a with
                      | false => rfl
                      | true => have hd : decide (a ≠ i) = true := decide_eq_true hai; simp [hc, hd] at hmf
                    simp [hai, hlen1 a hmaf]
              rw [h1]
              -- Now relate `prodList (finList n) (fun a => if mask a && decide (a ≠ i) then wt (g a) else 1)` to `prodList (finList n) (fun b => wt b ^ indegOf mask i g b)`!
              clear htg h1
              have hpow_sum : ∀ l : List (Fin n), l.Nodup →
                  prodList l (fun a => if mask a && decide (a ≠ i) then wt (g a) else 1) =
                    prodList (finList n) (fun b =>
                      wt b ^ sumList l (fun a => if mask a && decide (a ≠ i) && decide (g a = b) then 1 else 0)) := by
                intro l hnd
                induction l with
                | nil =>
                  simp only [prodList_nil, sumList_nil]
                  symm
                  have h0 : prodList (finList n) (fun b => wt b ^ 0) = prodList (finList n) (fun _ => 1) := by
                    apply prodList_congr; intro b _; exact Nat.pow_zero _
                  rw [h0, prodList_const, Nat.one_pow]
                | cons x xs ih =>
                  simp only [List.nodup_cons] at hnd
                  simp only [prodList_cons, sumList_cons]
                  rw [ih hnd.2]
                  by_cases hx : (mask x && decide (x ≠ i)) = true
                  · simp only [hx, ite_true, Bool.true_and]
                    rw [Nat.mul_comm]
                    have hmul := prodList_mul_at (finList n) (nodup_finList n) (g x) (mem_finList (g x))
                      (fun b => wt b ^ sumList xs (fun a => if mask a && decide (a ≠ i) && decide (g a = b) then 1 else 0)) (wt (g x))
                    rw [← hmul]
                    apply prodList_congr; intro b _
                    by_cases hbx : b = g x
                    · subst hbx; simp only [decide_true, ite_true, Nat.add_comm 1, Nat.pow_succ]
                    · have hxb : g x ≠ b := fun h => hbx h.symm
                      simp [hbx, hxb]
                  · have hxf : (mask x && decide (x ≠ i)) = false := by cases hc : mask x && decide (x ≠ i) <;> simp_all
                    simp only [hxf, Bool.false_eq_true, ite_false, Bool.false_and, Nat.one_mul]
                    apply prodList_congr; intro b _
                    simp
              exact hpow_sum (finList n) (nodup_finList n)
            · have htgf : isTreeOn mask i g = false := by cases hc : isTreeOn mask i g <;> simp_all
              simp [htgf]
          rw [sumMapsGen_congr hn _ _ _ (fun g _ => hprod_eq g)]
          rw [moon_weighted_tree_sum hn mask i hm_eq hmi wt, hwt_sum]
        · have hmaf : mask i = false := by cases hc : mask i <;> simp_all
          simp only [hmaf, Bool.false_eq_true, ite_false]
          have hzero : sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
              sumMapsGen n n hn allowed_T (fun _ => 0) := by
            apply sumMapsGen_congr hn; intro p hp_mem
            cases hc : isTreeOn (fun _ => true) i p with
            | false => rfl
            | true =>
              exfalso
              have hpi : p i = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).1
              have hda : dead i = false := hv.dead_empty_of_none hro i
              cases hqi : q i with
              | none =>
                have hm_t : mask i = true := by dsimp [mask, treeMask]; rw [hro]; simp [hqi]
                rw [hm_t] at hmaf; contradiction
              | some b =>
                have hmem := hp_mem i
                rw [hv.allowed_live_some i b hda hqi, List.mem_singleton] at hmem
                have hbi : b = i := hmem.symm.trans hpi
                rw [hbi] at hqi
                have hfix : iterate (qStep q) n i = i := iterate_fixed (by dsimp [qStep]; rw [hqi]) n
                have hne := hv.acyclic i
                rw [hfix, hqi] at hne; contradiction
          rw [hzero]
          exact sumMapsAux_zero n (Nat.le_refl n) _ _
      rw [sumList_congr (finList n) _ _ hterms]
      have hpull : sumList (finList n) (fun i => if mask i = true then wt i * n ^ (r - 2) else 0) =
          sumList (finList n) (fun i => (if mask i = true then wt i else 0) * n ^ (r - 2)) := by
        apply sumList_congr; intro i _; by_cases h : mask i = true <;> simp [h]
      rw [hpull, sumList_mul_right, hwt_sum]
      have hpow : n * n ^ (r - 2) = n ^ (r - 1) := by
        have hs : r - 1 = (r - 2) + 1 := by omega
        rw [hs, Nat.pow_succ, Nat.mul_comm]
      exact hpow
  | some r₀ =>
    dsimp [treeExtTarget]
    have hspec := hv.root_of_some r₀ hro
    have hmr0 : mask r₀ = true := by dsimp [mask, treeMask]; rw [hro]; simp
    -- Every root `i ≠ r₀` gives 0 trees because `dead r₀ = true` stays inside `dead` (`iterate p n r₀ = r₀ ≠ i`)!
    have hother0 : ∀ i : Fin n, i ≠ r₀ →
        sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) = 0 := by
      intro i hir
      have hzero : sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
          sumMapsGen n n hn allowed_T (fun _ => 0) := by
        apply sumMapsGen_congr hn; intro p hp_mem
        cases hc : isTreeOn (fun _ => true) i p with
        | false => rfl
        | true =>
          exfalso
          have hreach := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp hc).2 r₀
          have hr_ne : r₀ ≠ i := hir.symm
          simp only [hr_ne, ite_true, ite_false, Bool.true_and, decide_eq_true_eq] at hreach
          have hiter := hspec.2.2 p (fun a _ => hp_mem a) r₀ hspec.1
          rw [hiter] at hreach
          exact hr_ne hreach
      rw [hzero]
      exact sumMapsAux_zero n (Nat.le_refl n) _ _
    have hsum_r0 : sumList (finList n) (fun i =>
        sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0)) =
        sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) r₀ p then 1 else 0) := by
      have h1 : ∀ i ∈ finList n,
          sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) i p then 1 else 0) =
          if i = r₀ then sumMapsGen n n hn allowed_T (fun p => if isTreeOn (fun _ => true) r₀ p then 1 else 0) else 0 := by
        intro i _
        by_cases hir : i = r₀
        · subst hir; simp
        · simp [hir, hother0 i hir]
      rw [sumList_congr (finList n) _ _ h1]
      exact sumList_ite_eq_unique (finList n) (nodup_finList n) r₀ (mem_finList r₀) _
    rw [hsum_r0, hfixed_root r₀ hmr0 (fun r' hr' => by rw [hro] at hr'; exact Option.some.inj hr')]
    -- Check `countTrue mask = r + 1` and `wt r₀ = countTrue dead`!
    have hcnt_mask : countTrue mask = r + 1 := by
      have hadd := sumList_update_add (finList n) (nodup_finList n) r₀ (mem_finList r₀)
        (fun u => if !dead u && decide (q u = none) then 1 else 0)
        (fun u => if mask u then 1 else 0)
        (fun u _ hne => by
          have hm_eq : mask u = (!dead u && decide (q u = none)) := by
            dsimp [mask, treeMask]; rw [hro]; simp [hne]
          rw [hm_eq])
      have hm_r0_eq : (if mask r₀ = true then (1 : Nat) else 0) = 1 := by simp [hmr0]
      have hf_r0_eq : (if !dead r₀ && decide (q r₀ = none) then (1 : Nat) else 0) = 0 := by simp [hspec.1]
      rw [hm_r0_eq, hf_r0_eq] at hadd
      change countTrue mask + 0 = r + 1 at hadd
      omega
    have hwt_r0 : wt r₀ = countTrue dead := by
      unfold wt countTrue
      apply sumList_congr; intro a _
      by_cases hda : dead a = true
      · have hca : compRoot a = r₀ := by dsimp [compRoot, compRootOf]; rw [hro]; simp [hda]
        rw [hca]; simp [hda]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        have hne : rootOf q a ≠ r₀ := by
          intro heq
          have hdr := hdead_rootOf a hdaf
          rw [heq, hspec.1] at hdr; contradiction
        have hca : compRoot a = rootOf q a := by dsimp [compRoot, compRootOf]; rw [hro]; simp [hdaf]
        rw [hca]; simp [hdaf, hne]
    -- Factor out `deadProd` from the product!
    have hfactor : ∀ g : Fin n → Fin n,
        prodList (finList n) (fun a =>
          if mask a && decide (a ≠ r₀) then wt (g a) else if a = r₀ then 1 else (allowed_T a).length) =
        deadProd * prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1) := by
      intro g
      dsimp [deadProd]
      rw [← prodList_mul]
      apply prodList_congr; intro a _
      by_cases hm : (mask a && decide (a ≠ r₀)) = true
      · have har0 : a ≠ r₀ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hm).2
        have hma : mask a = true := (Bool.and_eq_true _ _ |>.mp hm).1
        have hda : dead a = false := by
          dsimp [mask, treeMask] at hma; rw [hro] at hma
          simp only [har0, decide_false, Bool.false_or] at hma
          cases hc : dead a <;> simp_all
        simp only [hm, ite_true, hda, Bool.false_eq_true, ite_false, Nat.one_mul]
      · have hmf : (mask a && decide (a ≠ r₀)) = false := by cases hc : mask a && decide (a ≠ r₀) <;> simp_all
        simp only [hmf, Bool.false_eq_true, ite_false, Nat.mul_one]
        by_cases har0 : a = r₀
        · subst har0; simp [hspec.1, hspec.2.1]
        · have hmaf : mask a = false := by
            cases hc : mask a with
            | false => rfl
            | true => have hd : decide (a ≠ r₀) = true := decide_eq_true har0; simp [hc, hd] at hmf
          by_cases hda : dead a = true
          · simp [har0, hda]
          · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
            have hqa_some : ∃ b, q a = some b := by
              cases hqa : q a with
              | none =>
                exfalso
                have hm_t : mask a = true := by dsimp [mask, treeMask]; rw [hro]; simp [hdaf, hqa]
                rw [hm_t] at hmaf; contradiction
              | some b => exact ⟨b, rfl⟩
            obtain ⟨b, hb⟩ := hqa_some
            simp [har0, hdaf, hv.allowed_live_some a b hdaf hb]
    have hfactor_sum : sumMapsGen n n hn (fun _ => finList n) (fun g =>
        if isTreeOn mask r₀ g = true then
          prodList (finList n) (fun a =>
            if mask a && decide (a ≠ r₀) then wt (g a) else if a = r₀ then 1 else (allowed_T a).length)
        else 0) =
        deadProd * sumMapsGen n n hn (fun _ => finList n) (fun g =>
          if isTreeOn mask r₀ g = true then
            prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1)
          else 0) := by
      rw [← sumMapsGen_mul_left]
      apply sumMapsGen_congr hn; intro g _
      by_cases htg : isTreeOn mask r₀ g = true
      · simp only [htg, ite_true, hfactor g]
      · have htgf : isTreeOn mask r₀ g = false := by cases hc : isTreeOn mask r₀ g <;> simp_all
        simp [htgf]
    rw [hfactor_sum]
    by_cases hr0 : r = 0
    · simp only [hr0, ite_true]
      -- When `r = 0`, `countTrue mask = 1`, unique tree `g = id` gives `1`!
      have hcnt1 : countTrue mask = 1 := by omega
      have huniq_u : ∀ a : Fin n, mask a = true → a = r₀ := by
        intro a ha
        by_cases heq : a = r₀
        · exact heq
        · exfalso
          have hsub := sumList_update_add (finList n) (nodup_finList n) r₀ (mem_finList r₀)
            (fun x => if mask x then 1 else 0) (updateFun (fun x => if mask x then 1 else 0) r₀ 0)
            (fun x _ hne => updateFun_ne _ 0 hne)
          simp only [updateFun_self, hmr0, ite_true] at hsub
          have hmem_a := sumList_mem_le (finList n) (updateFun (fun x => if mask x then 1 else 0) r₀ 0) (mem_finList a)
          rw [updateFun_ne _ 0 heq] at hmem_a
          simp only [ha, ite_true] at hmem_a
          change _ + 1 = countTrue mask + 0 at hsub
          omega
      have hsing : ∀ g : Fin n → Fin n,
          (if isTreeOn mask r₀ g = true then
            prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1)
          else 0) =
          if (finList n).all (fun a => decide (g a = a)) then 1 else 0 := by
        intro g
        by_cases hall_id : (finList n).all (fun a => decide (g a = a)) = true
        · have hgid : ∀ a, g a = a := fun a => of_decide_eq_true ((all_finList_iff _).mp hall_id a)
          have htg : isTreeOn mask r₀ g = true := by
            simp only [isTreeOn, Bool.and_eq_true, decide_eq_true_eq, all_finList_iff]
            refine ⟨hgid r₀, fun a => ?_⟩
            by_cases hma : mask a = true
            · have ha_eq := huniq_u a hma; subst ha_eq; simp [hma]
            · have hmaf : mask a = false := by cases hc : mask a <;> simp_all
              simp [hmaf, hgid a]
          simp only [hall_id, htg, ite_true]
          have hprod1 : prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1) =
              prodList (finList n) (fun _ => 1) := by
            apply prodList_congr; intro a _
            by_cases har0 : a = r₀
            · simp [har0]
            · have hmaf : mask a = false := by
                cases hc : mask a with
                | false => rfl
                | true => exact absurd (huniq_u a hc) har0
              simp [hmaf]
          rw [hprod1, prodList_const, Nat.one_pow]
        · have hall_f : (finList n).all (fun a => decide (g a = a)) = false := by
            cases hc : (finList n).all (fun a => decide (g a = a)) <;> simp_all
          have htgf : isTreeOn mask r₀ g = false := by
            cases hc : isTreeOn mask r₀ g with
            | false => rfl
            | true =>
              exfalso
              have htc := Bool.and_eq_true _ _ |>.mp hc
              have hgi : g r₀ = r₀ := of_decide_eq_true htc.1
              have hhall := (all_finList_iff _).mp htc.2
              have hid : (finList n).all (fun a => decide (g a = a)) = true := by
                rw [all_finList_iff]; intro a; rw [decide_eq_true_eq]
                by_cases hma : mask a = true
                · have ha_eq := huniq_u a hma; subst ha_eq; exact hgi
                · have hmaf : mask a = false := by cases hcm : mask a <;> simp_all
                  have hsp := hhall a
                  simp only [hmaf, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hsp
                  exact hsp
              rw [hid] at hall_f; contradiction
          simp [hall_f, htgf]
      rw [sumMapsGen_congr hn _ _ _ (fun g _ => hsing g)]
      rw [sumMapsGen_unique hn (fun _ => finList n) (fun _ => nodup_finList n) (fun a => a) (fun a => mem_finList a) 1]
      exact Nat.mul_one _
    · -- Case `r ≥ 1`: `countTrue mask = (r - 1) + 2`!
      simp only [hr0, ite_false]
      have hm_eq : countTrue mask = (r - 1) + 2 := by omega
      have hprod_indeg : ∀ g : Fin n → Fin n,
          prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1) =
          prodList (finList n) (fun b => wt b ^ indegOf mask r₀ g b) := by
        intro g
        have hpow_sum : ∀ l : List (Fin n), l.Nodup →
            prodList l (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1) =
              prodList (finList n) (fun b =>
                wt b ^ sumList l (fun a => if mask a && decide (a ≠ r₀) && decide (g a = b) then 1 else 0)) := by
          intro l hnd
          induction l with
          | nil =>
            simp only [prodList_nil, sumList_nil]
            symm
            have h0 : prodList (finList n) (fun b => wt b ^ 0) = prodList (finList n) (fun _ => 1) := by
              apply prodList_congr; intro b _; exact Nat.pow_zero _
            rw [h0, prodList_const, Nat.one_pow]
          | cons x xs ih =>
            simp only [List.nodup_cons] at hnd
            simp only [prodList_cons, sumList_cons]
            rw [ih hnd.2]
            by_cases hx : (mask x && decide (x ≠ r₀)) = true
            · simp only [hx, ite_true, Bool.true_and]
              rw [Nat.mul_comm]
              have hmul := prodList_mul_at (finList n) (nodup_finList n) (g x) (mem_finList (g x))
                (fun b => wt b ^ sumList xs (fun a => if mask a && decide (a ≠ r₀) && decide (g a = b) then 1 else 0)) (wt (g x))
              rw [← hmul]
              apply prodList_congr; intro b _
              by_cases hbx : b = g x
              · subst hbx; simp only [decide_true, ite_true, Nat.add_comm 1, Nat.pow_succ]
              · have hxb : g x ≠ b := fun h => hbx h.symm
                simp [hbx, hxb]
            · have hxf : (mask x && decide (x ≠ r₀)) = false := by cases hc : mask x && decide (x ≠ r₀) <;> simp_all
              simp only [hxf, Bool.false_eq_true, ite_false, Bool.false_and, Nat.one_mul]
              apply prodList_congr; intro b _
              simp
        exact hpow_sum (finList n) (nodup_finList n)
      have hcongr_moon : sumMapsGen n n hn (fun _ => finList n) (fun g =>
          if isTreeOn mask r₀ g = true then
            prodList (finList n) (fun a => if mask a && decide (a ≠ r₀) then wt (g a) else 1)
          else 0) =
          sumMapsGen n n hn (fun _ => finList n) (fun g =>
            if isTreeOn mask r₀ g = true then
              prodList (finList n) (fun b => wt b ^ indegOf mask r₀ g b)
            else 0) := by
        apply sumMapsGen_congr hn; intro g _
        by_cases htg : isTreeOn mask r₀ g = true
        · simp only [htg, ite_true, hprod_indeg g]
        · have htgf : isTreeOn mask r₀ g = false := by
            cases hc : isTreeOn mask r₀ g with
            | false => rfl
            | true => exact absurd hc htg
          simp [htgf]
      rw [hcongr_moon, moon_weighted_tree_sum hn mask r₀ hm_eq hmr0 wt, hwt_sum, hwt_r0, Nat.mul_assoc]

/-! ## Section 4: Exact Distributional Equivalence for Defective Parking -/

-- Block 4A: Acyclicity, Filter Peeling, and Cycle Obstruction Helpers

theorem reaches_fixed_in_n {n : Nat} (p : Fin n → Fin n) (i : Fin n) (hpi : p i = i)
    (a : Fin n) (hex : ∃ T, iterate p T a = i) :
    iterate p n a = i := by
  by_cases hreach : iterate p n a = i
  · exact hreach
  · exfalso
    have hne_all : ∀ t ≤ n, iterate p t a ≠ i := fun t ht heq =>
      hreach (iterate_ge_fixed hpi heq n ht)
    obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ := fin_pigeonhole (fun t : Fin (n + 1) => iterate p t.val a)
    have hcycle : ∀ m : Nat, ∃ s < t₂.val, iterate p m a = iterate p s a := by
      apply strong_nat_ind
      intro m ihm
      by_cases hm : m < t₂.val
      · exact ⟨m, hm, rfl⟩
      · have hdiff : m - (t₂.val - t₁.val) < m := by omega
        have s1 : m = (m - t₂.val) + t₂.val := by omega
        have s2 : m - (t₂.val - t₁.val) = (m - t₂.val) + t₁.val := by omega
        have heq : iterate p m a = iterate p (m - (t₂.val - t₁.val)) a := by
          calc iterate p m a
            _ = iterate p ((m - t₂.val) + t₂.val) a := by rw [← s1]
            _ = iterate p (m - t₂.val) (iterate p t₂.val a) := iterate_add p (m - t₂.val) t₂.val a
            _ = iterate p (m - t₂.val) (iterate p t₁.val a) := by rw [← ht_eq]
            _ = iterate p ((m - t₂.val) + t₁.val) a := (iterate_add p (m - t₂.val) t₁.val a).symm
            _ = iterate p (m - (t₂.val - t₁.val)) a := by rw [← s2]
        obtain ⟨s, hs_lt, hs_eq⟩ := ihm _ hdiff
        exact ⟨s, hs_lt, heq.trans hs_eq⟩
    obtain ⟨T, hT⟩ := hex
    obtain ⟨s, hs_lt, hs_eq⟩ := hcycle T
    have ht2_le : t₂.val ≤ n := Nat.le_of_lt_succ t₂.isLt
    have hne := hne_all s (by omega)
    rw [hT] at hs_eq
    exact hne hs_eq.symm

theorem sumMapsAux_peel_filter {m r : Nat} (k : Nat) (hk : k ≤ m)
    (allowed : Fin m → List (Fin r)) (f : Fin m → Fin r)
    (j : Fin m) (hj : j.val < k) (l : List (Fin r)) (pred : Fin r → Bool)
    (w : (Fin m → Fin r) → Nat) :
    sumList l (fun y =>
      if pred y then sumMapsAux m r k hk (updateFun allowed j [y]) f w else 0) =
      sumMapsAux m r k hk (updateFun allowed j (l.filter pred)) f w := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hjeq]
      clear ih hj hjk hjeq
      induction l with
      | nil =>
        simp [sumMapsAux]
      | cons y ys ihl =>
        simp only [sumList_cons, List.filter_cons]
        by_cases hy : pred y = true
        · simp only [hy, ite_true]
          rw [ihl]
          simp only [sumMapsAux, updateFun_self, sumList_cons, sumList_nil, Nat.add_zero]
          congr 1
          · apply sumMapsAux_allowed_congr
            intro i _
            have hne : i ≠ ⟨k, hk⟩ := fun h => by
              have hv := congrArg Fin.val h; change i.val = k at hv; omega
            rw [updateFun_ne _ _ hne, updateFun_ne _ _ hne]
          · apply sumList_congr; intro v _
            apply sumMapsAux_allowed_congr
            intro i _
            have hne : i ≠ ⟨k, hk⟩ := fun h => by
              have hv := congrArg Fin.val h; change i.val = k at hv; omega
            rw [updateFun_ne _ _ hne, updateFun_ne _ _ hne]
        · have hyf : pred y = false := by cases hc : pred y <;> simp_all
          simp only [hyf, Bool.false_eq_true, ite_false, Nat.zero_add]
          exact ihl
    · have hlt : j.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hjk (congrArg Fin.val h).symm
      have hstep : ∀ y : Fin r,
          sumMapsAux m r (k + 1) hk (updateFun allowed j [y]) f w =
          sumList (allowed ⟨k, hk⟩) (fun v =>
            sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) (updateFun allowed j [y]) (updateFun f ⟨k, hk⟩ v) w) := by
        intro y
        simp only [sumMapsAux, updateFun_ne _ _ hne]
      have h1 : sumList l (fun y =>
          if pred y then sumMapsAux m r (k + 1) hk (updateFun allowed j [y]) f w else 0) =
          sumList l (fun y => sumList (allowed ⟨k, hk⟩) (fun v =>
            if pred y then sumMapsAux m r k (Nat.le_trans (Nat.le_succ k) hk) (updateFun allowed j [y]) (updateFun f ⟨k, hk⟩ v) w else 0)) := by
        apply sumList_congr; intro y _
        by_cases hy : pred y = true
        · simp only [hy, ite_true, hstep y]
        · have hyf : pred y = false := by cases hc : pred y <;> simp_all
          simp only [hyf, Bool.false_eq_true, ite_false]
          symm
          have hz : sumList (allowed ⟨k, hk⟩) (fun _ => 0) = 0 := by rw [sumList_const, Nat.mul_zero]
          exact hz
      rw [h1, sumList_comm]
      simp only [sumMapsAux, updateFun_ne _ _ hne]
      apply sumList_congr; intro v _
      exact ih (Nat.le_trans (Nat.le_succ k) hk) (updateFun f ⟨k, hk⟩ v) hlt

theorem sumMapsGen_peel_filter {m r : Nat} (hr : 0 < r)
    (allowed : Fin m → List (Fin r)) (j : Fin m) (pred : Fin r → Bool)
    (w : (Fin m → Fin r) → Nat) :
    sumList (allowed j) (fun y =>
      if pred y then sumMapsGen m r hr (updateFun allowed j [y]) w else 0) =
      sumMapsGen m r hr (updateFun allowed j ((allowed j).filter pred)) w :=
  sumMapsAux_peel_filter m (Nat.le_refl m) allowed _ j j.isLt (allowed j) pred w

theorem qAcyclic_clear_comp {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q)
    (cur : Fin n) :
    let q' : Fin n → Option (Fin n) := fun a => if rootOf q a = cur then none else q a
    qAcyclic q' := by
  intro q' a
  by_cases ha : rootOf q a = cur
  · have hfix : iterate (qStep q') n a = a := by
      have hqa : q' a = none := by simp [q', ha]
      exact iterate_fixed (by simp [qStep, hqa]) n
    rw [hfix]
    simp [q', ha]
  · have hstep : ∀ t : Nat, iterate (qStep q') t a = iterate (qStep q) t a := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [iterate_succ, iterate_succ, iht]
        have hne : rootOf q (iterate (qStep q) t a) ≠ cur := by
          have heq : rootOf q (iterate (qStep q) t a) = rootOf q a := by
            clear iht
            induction t with
            | zero => rfl
            | succ t iht2 =>
              rw [iterate_succ]
              dsimp [qStep]
              cases hc : q (iterate (qStep q) t a) with
              | none => exact iht2
              | some b => exact (rootOf_step hq hc).symm.trans iht2
          rw [heq]; exact ha
        dsimp [qStep, q']
        simp [hne]
    rw [hstep n]
    have hro_ne : rootOf q (iterate (qStep q) n a) ≠ cur := by
      change rootOf q (rootOf q a) ≠ cur
      rw [rootOf_self q (q_rootOf hq a)]
      exact ha
    simp [q', hro_ne, hq a]

theorem qAcyclic_update {n : Nat} {q : Fin n → Option (Fin n)} (hq : qAcyclic q)
    {cur y : Fin n} (hqcur : q cur = none) (hne : rootOf q y ≠ cur) :
    qAcyclic (updateFun q cur (some y)) := by
  intro a
  let q' := updateFun q cur (some y)
  have hagree_ne : ∀ b : Fin n, rootOf q b ≠ cur →
      (∀ t : Nat, iterate (qStep q') t b = iterate (qStep q) t b) ∧
      q' (rootOf q b) = none := by
    intro b hb
    have hro_ne : ∀ t : Nat, rootOf q (iterate (qStep q) t b) = rootOf q b := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [iterate_succ]
        dsimp [qStep]
        cases hc : q (iterate (qStep q) t b) with
        | none => exact iht
        | some d => exact (rootOf_step hq hc).symm.trans iht
    have hiter : ∀ t : Nat, iterate (qStep q') t b = iterate (qStep q) t b := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [iterate_succ, iterate_succ, iht]
        have hne_cur : iterate (qStep q) t b ≠ cur := by
          intro h
          have h1 := hro_ne t
          rw [h, rootOf_self q hqcur] at h1
          exact hb h1.symm
        dsimp [qStep, q']
        rw [updateFun_ne q _ hne_cur]
    have hro_ne_cur : rootOf q b ≠ cur := hb
    refine ⟨hiter, ?_⟩
    dsimp [q']
    rw [updateFun_ne q _ hro_ne_cur]
    exact q_rootOf hq b
  by_cases ha : rootOf q a = cur
  · have hq_a : ∀ c d, q c = some d → qStep q' c = d := by
      intro c d hcd
      have hne_c : c ≠ cur := fun h => by subst h; rw [hqcur] at hcd; contradiction
      dsimp [qStep, q']; rw [updateFun_ne q _ hne_c, hcd]
    obtain ⟨t₀, _, ht₀_eq, _⟩ := q_reaches_rootOf hq (p := qStep q') hq_a a
    rw [ha] at ht₀_eq
    have hstep1 : iterate (qStep q') (t₀ + 1) a = y := by
      rw [iterate_succ, ht₀_eq]
      simp [qStep, q']
    have hfix_ry : qStep q' (rootOf q y) = rootOf q y := by
      dsimp [qStep]; rw [(hagree_ne y hne).2]
    have hreach_y : iterate (qStep q') (n + (t₀ + 1)) a = rootOf q y := by
      rw [iterate_add, hstep1]
      rw [(hagree_ne y hne).1 n]
      rfl
    have hfix_n := reaches_fixed_in_n (qStep q') (rootOf q y) hfix_ry a ⟨n + (t₀ + 1), hreach_y⟩
    rw [hfix_n]
    exact (hagree_ne y hne).2
  · rw [(hagree_ne a ha).1 n]
    exact (hagree_ne a ha).2

theorem walkStep_dead_none {n : Nat} (g : Fin n → Fin n) (occ dead : Fin n → Bool)
    (hclosed : ∀ a : Fin n, dead a = true → dead (g a) = true)
    (hocc : ∀ a : Fin n, dead a = true → occ a = true)
    (cur : Fin n) (hcur : dead cur = true) (fuel disp : Nat) :
    walkStep g occ cur fuel disp = none := by
  induction fuel generalizing cur disp with
  | zero => rfl
  | succ fuel ih =>
    simp only [walkStep, hocc cur hcur, ite_true]
    exact ih (g cur) (hclosed cur hcur) (disp + 1)

theorem cycle_in_q_not_rootedTree {n : Nat} (_hn : 0 < n) (q : Fin n → Option (Fin n))
    (hq : qAcyclic q) (p : Fin n → Fin n)
    (hpq : ∀ c d : Fin n, q c = some d → p c = d)
    (cur y : Fin n) (_hcur : q cur = none) (hpy : p cur = y) (hne : y ≠ cur)
    (hro : rootOf q y = cur) :
    isRootedTree p = false := by
  cases hc : isRootedTree p with
  | false => rfl
  | true =>
    exfalso
    unfold isRootedTree at hc
    rw [List.any_eq_true] at hc
    obtain ⟨i, _, hi⟩ := hc
    have hpi : p i = i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).1
    obtain ⟨t₀, _, ht₀_eq, ht₀_q⟩ := q_reaches_rootOf hq hpq y
    rw [hro] at ht₀_eq
    have hloop : iterate p (t₀ + 1) cur = cur := by
      change iterate p t₀ (p cur) = cur
      rw [hpy, ht₀_eq]
    have hnot_i : ∀ s ≤ t₀, iterate p s cur ≠ i := by
      intro s hs heq
      cases s with
      | zero =>
        change cur = i at heq
        subst heq
        exact hne (hpy.symm.trans hpi)
      | succ s' =>
        change iterate p s' (p cur) = i at heq
        rw [hpy] at heq
        obtain ⟨d, hd⟩ := ht₀_q s' (by omega)
        rw [heq] at hd
        have hpd : p i = d := hpq i d hd
        have hdi : d = i := hpd.symm.trans hpi
        rw [hdi] at hd
        have hfix : iterate (qStep q) n i = i := iterate_fixed (by dsimp [qStep]; rw [hd]) n
        have hqnone := hq i
        change q (iterate (qStep q) n i) = none at hqnone
        rw [hfix, hd] at hqnone; contradiction
    have hcycle : ∀ m : Nat, ∃ s ≤ t₀, iterate p m cur = iterate p s cur := by
      apply strong_nat_ind
      intro m ihm
      by_cases hm : m ≤ t₀
      · exact ⟨m, hm, rfl⟩
      · have hdiff : m - (t₀ + 1) < m := by omega
        have heq_m : iterate p m cur = iterate p (m - (t₀ + 1)) cur := by
          have hs : m = (m - (t₀ + 1)) + (t₀ + 1) := by omega
          calc iterate p m cur
            _ = iterate p ((m - (t₀ + 1)) + (t₀ + 1)) cur := by rw [← hs]
            _ = iterate p (m - (t₀ + 1)) (iterate p (t₀ + 1) cur) := iterate_add p (m - (t₀ + 1)) (t₀ + 1) cur
            _ = iterate p (m - (t₀ + 1)) cur := by rw [hloop]
        obtain ⟨s, hs_le, hs_eq⟩ := ihm _ hdiff
        exact ⟨s, hs_le, heq_m.trans hs_eq⟩
    obtain ⟨s, hs_le, hs_eq⟩ := hcycle n
    have hreach : iterate p n cur = i := by
      by_cases hci : cur = i
      · subst hci; exact iterate_fixed hpi n
      · have hspec := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp hi).2 cur
        simp only [hci, ite_true, ite_false, Bool.true_and, decide_eq_true_eq] at hspec
        exact hspec
    rw [hreach] at hs_eq
    exact hnot_i s hs_le hs_eq.symm

theorem r_zero_all_dead {n : Nat} (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (hq : qAcyclic q)
    (hlive : ∀ a b : Fin n, q a = some b → dead a = false ∧ dead b = false)
    (hr0 : countTrue (fun u => !dead u && decide (q u = none)) = 0) :
    countTrue dead = n := by
  have hall_dead : ∀ a : Fin n, dead a = true := by
    intro a
    by_cases hda : dead a = true
    · exact hda
    · exfalso
      have hdaf : dead a = false := by cases hc : dead a <;> simp_all
      have hstep : ∀ t : Nat, dead (iterate (qStep q) t a) = false := by
        intro t
        induction t with
        | zero => exact hdaf
        | succ t iht =>
          rw [iterate_succ]; dsimp [qStep]
          cases hc : q (iterate (qStep q) t a) with
          | none => exact iht
          | some b => exact (hlive _ _ hc).2
      have hdro := hstep n
      have hqro : q (rootOf q a) = none := hq a
      have hmem := sumList_mem_le (finList n)
        (fun u => if !dead u && decide (q u = none) then 1 else 0) (mem_finList (rootOf q a))
      change dead (rootOf q a) = false at hdro
      simp only [hdro, Bool.not_false, hqro, decide_true, Bool.true_and, ite_true] at hmem
      change 1 ≤ countTrue (fun u => !dead u && decide (q u = none)) at hmem
      omega
  unfold countTrue
  have h1 : sumList (finList n) (fun x => if dead x = true then 1 else 0) =
      sumList (finList n) (fun _ => 1) := by
    apply sumList_congr; intro x _; simp [hall_dead x]
  rw [h1, sumList_const, length_finList, Nat.mul_one]

-- Block 4B: ValidDualState and Invariant Preservation

theorem nodup_filter {α : Type} (l : List α) (hnd : l.Nodup) (pred : α → Bool) :
    (l.filter pred).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hx : pred x = true
    · simp only [hx, ite_true, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
    · have hxf : pred x = false := by cases hc : pred x <;> simp_all
      simp only [hxf, Bool.false_eq_true, ite_false]
      exact ih hnd.2

theorem length_filter_finList (pred : Fin n → Bool) :
    ((finList n).filter pred).length = countTrue pred := by
  unfold countTrue
  induction (finList n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, sumList_cons]
    by_cases hx : pred x = true
    · simp [hx, ih]; omega
    · have hxf : pred x = false := by cases hc : pred x <;> simp_all
      simp [hxf, ih]

theorem prodList_pow_mask {n : Nat} (pred : Fin n → Bool) (c : Nat) :
    prodList (finList n) (fun a => if pred a then c else 1) = c ^ countTrue pred := by
  unfold countTrue
  induction (finList n) with
  | nil => simp
  | cons x xs ih =>
    simp only [prodList_cons, sumList_cons]
    rw [ih]
    by_cases hx : pred x = true
    · simp only [hx, ite_true, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
    · have hxf : pred x = false := by cases hc : pred x <;> simp_all
      simp [hxf]

structure ValidDualState (n : Nat) (occ : Fin n → Bool) (q : Fin n → Option (Fin n))
    (dead : Fin n → Bool) (allowed_M allowed_T : Fin n → List (Fin n))
    (root_opt : Option (Fin n)) : Prop where
  tree_ok : ValidTreeState n q dead allowed_T root_opt
  m_live_some : ∀ a b : Fin n, dead a = false → q a = some b → allowed_M a = [b]
  m_live_none : ∀ a : Fin n, dead a = false → q a = none → allowed_M a = finList n
  m_dead_nodup : ∀ a : Fin n, dead a = true → (allowed_M a).Nodup
  m_dead_closed : ∀ a v : Fin n, dead a = true → v ∈ allowed_M a → dead v = true
  occ_of_dead : ∀ a : Fin n, dead a = true → occ a = true
  occ_of_live_some : ∀ a b : Fin n, dead a = false → q a = some b → occ a = true
  dead_prod_eq : ∀ r₀ : Fin n, root_opt = some r₀ →
    prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) =
      prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1) * countTrue dead

theorem validDualState_init {n : Nat} :
    ValidDualState n (fun _ => false) (fun _ => none) (fun _ => false)
      (fun _ => finList n) (fun _ => finList n) none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; rfl
    · intro a b h; contradiction
    · intro a b _ h; contradiction
    · intro a _ _; rfl
    · intro a h; contradiction
    · intro a v h; contradiction
    · intro _ a; rfl
    · intro r₀ h; contradiction
  · intro a b _ h; contradiction
  · intro a _ _; rfl
  · intro a h; contradiction
  · intro a v h; contradiction
  · intro a h; contradiction
  · intro a b _ h; contradiction
  · intro r₀ h; contradiction

theorem dual_base_empty {n : Nat} (hn : 0 < n) (occ : Fin n → Bool)
    (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (allowed_M allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n))
    (hvs : ValidDualState n occ q dead allowed_M allowed_T root_opt) :
    sumMapsGen n n hn allowed_M (fun _ => 1) =
      n * sumMapsGen n n hn allowed_T (fun p => if isRootedTree p then 1 else 0) := by
  let r := countTrue (fun u => !dead u && decide (q u = none))
  let deadProd_M := prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1)
  let deadProd_T := prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1)
  have hm_prod : sumMapsGen n n hn allowed_M (fun _ => 1) = deadProd_M * n ^ r := by
    have hp := sumMapsGen_prod hn allowed_M (fun _ _ => 1)
    have hconst1 : (fun _ : Fin n → Fin n => prodList (finList n) (fun _ => 1)) = (fun _ => 1) := by
      funext _; rw [prodList_const, Nat.one_pow]
    rw [hconst1] at hp
    rw [hp]
    have hsplit : prodList (finList n) (fun a => sumList (allowed_M a) (fun _ => 1)) =
        prodList (finList n) (fun a =>
          (if dead a then (allowed_M a).length else 1) *
          (if !dead a && decide (q a = none) then n else 1)) := by
      apply prodList_congr; intro a _
      rw [sumList_const, Nat.mul_one]
      by_cases hda : dead a = true
      · simp [hda]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        cases hqa : q a with
        | none =>
          simp [hdaf, hvs.m_live_none a hdaf hqa, length_finList]
        | some b =>
          simp [hdaf, hvs.m_live_some a b hdaf hqa]
    rw [hsplit, prodList_mul, prodList_pow_mask]
  rw [hm_prod, treeExtCount_root hn q dead allowed_T root_opt hvs.tree_ok]
  dsimp [treeExtTarget]
  cases hro : root_opt with
  | none =>
    have hdm1 : deadProd_M = 1 := by
      dsimp [deadProd_M]
      have h1 : prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) =
          prodList (finList n) (fun _ => 1) := by
        apply prodList_congr; intro a _; simp [hvs.tree_ok.dead_empty_of_none hro a]
      rw [h1, prodList_const, Nat.one_pow]
    have hr_ge1 : r ≥ 1 := by
      have h0 : Fin n := ⟨0, hn⟩
      have hro_d : dead (rootOf q h0) = false := hvs.tree_ok.dead_empty_of_none hro _
      have hro_q : q (rootOf q h0) = none := hvs.tree_ok.acyclic h0
      have hmem := sumList_mem_le (finList n)
        (fun u => if !dead u && decide (q u = none) then 1 else 0) (mem_finList (rootOf q h0))
      simp only [hro_d, Bool.not_false, hro_q, decide_true, Bool.true_and, ite_true] at hmem
      exact hmem
    rw [hdm1, Nat.one_mul]
    have hs : r = (r - 1) + 1 := by omega
    exact (congrArg (n ^ ·) hs).trans (by rw [Nat.pow_succ, Nat.mul_comm])
  | some r₀ =>
    have hdm_eq := hvs.dead_prod_eq r₀ hro
    change deadProd_M = deadProd_T * countTrue dead at hdm_eq
    change deadProd_M * n ^ r = n * (if r = 0 then deadProd_T else deadProd_T * countTrue dead * n ^ (r - 1))
    rw [hdm_eq]
    by_cases hr0 : r = 0
    · simp only [hr0, ite_true, Nat.pow_zero, Nat.mul_one]
      have hcnt_n := r_zero_all_dead q dead hvs.tree_ok.acyclic hvs.tree_ok.live_edges_ok hr0
      rw [hcnt_n, Nat.mul_comm]
    · simp only [hr0, ite_false]
      have hs : r = (r - 1) + 1 := by omega
      have hpow : n ^ r = n * n ^ (r - 1) :=
        (congrArg (n ^ ·) hs).trans (by rw [Nat.pow_succ, Nat.mul_comm])
      rw [hpow]
      ac_rfl

theorem validDualState_occ {n : Nat} {occ : Fin n → Bool} {q : Fin n → Option (Fin n)}
    {dead : Fin n → Bool} {allowed_M allowed_T : Fin n → List (Fin n)}
    {root_opt : Option (Fin n)}
    (hvs : ValidDualState n occ q dead allowed_M allowed_T root_opt) (v : Fin n) :
    ValidDualState n (updateBool occ v true) q dead allowed_M allowed_T root_opt := by
  refine ⟨hvs.tree_ok, hvs.m_live_some, hvs.m_live_none, hvs.m_dead_nodup, hvs.m_dead_closed, ?_, ?_, hvs.dead_prod_eq⟩
  · intro a hda
    by_cases hav : a = v
    · subst hav; simp [updateBool]
    · simp [updateBool, hav, hvs.occ_of_dead a hda]
  · intro a b hda hqa
    by_cases hav : a = v
    · subst hav; simp [updateBool]
    · simp [updateBool, hav, hvs.occ_of_live_some a b hda hqa]

theorem validDualState_live {n : Nat} {occ : Fin n → Bool} {q : Fin n → Option (Fin n)}
    {dead : Fin n → Bool} {allowed_M allowed_T : Fin n → List (Fin n)}
    {root_opt : Option (Fin n)}
    (hvs : ValidDualState n occ q dead allowed_M allowed_T root_opt)
    {cur y : Fin n} (hocc_cur : occ cur = true) (hd_cur : dead cur = false)
    (hq_cur : q cur = none) (hd_y : dead y = false) (hne : rootOf q y ≠ cur) :
    ValidDualState n occ (updateFun q cur (some y)) dead
      (updateFun allowed_M cur [y]) (updateFun allowed_T cur [y]) root_opt := by
  let q' := updateFun q cur (some y)
  let aM' := updateFun allowed_M cur [y]
  let aT' := updateFun allowed_T cur [y]
  have htree' : ValidTreeState n q' dead aT' root_opt := by
    refine ⟨qAcyclic_update hvs.tree_ok.acyclic hq_cur hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hac : a = cur
      · subst hac; simp only [q', updateFun_self, Option.some.injEq] at hab; subst hab; exact ⟨hd_cur, hd_y⟩
      · simp only [q', updateFun_ne _ _ hac] at hab; exact hvs.tree_ok.live_edges_ok a b hab
    · intro a b hda hqa
      by_cases hac : a = cur
      · subst hac; simp only [q', updateFun_self, Option.some.injEq] at hqa; subst hqa; simp [aT']
      · simp only [q', updateFun_ne _ _ hac] at hqa; simp only [aT', updateFun_ne _ _ hac]
        exact hvs.tree_ok.allowed_live_some a b hda hqa
    · intro a hda hqa
      have hac : a ≠ cur := fun h => by subst h; simp [q'] at hqa
      simp only [q', updateFun_ne _ _ hac] at hqa
      simp only [aT', updateFun_ne _ _ hac]
      exact hvs.tree_ok.allowed_live_none a hda hqa
    · intro a hda
      have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
      simp only [aT', updateFun_ne _ _ hac]; exact hvs.tree_ok.allowed_dead_nodup a hda
    · intro a v hda hv
      have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
      simp only [aT', updateFun_ne _ _ hac] at hv; exact hvs.tree_ok.allowed_dead_closed a v hda hv
    · exact hvs.tree_ok.dead_empty_of_none
    · intro r₀ hro
      have hspec := hvs.tree_ok.root_of_some r₀ hro
      have hrc : r₀ ≠ cur := fun h => by subst h; rw [hd_cur] at hspec; exact absurd hspec.1 Bool.false_ne_true
      refine ⟨hspec.1, by simp [aT', hrc, hspec.2.1], fun p hp a hda => ?_⟩
      apply hspec.2.2 p (fun x hdx => ?_) a hda
      have hxc : x ≠ cur := fun h => by subst h; rw [hd_cur] at hdx; contradiction
      have hx := hp x hdx
      simp only [aT', updateFun_ne _ _ hxc] at hx
      exact hx
  refine ⟨htree', ?_, ?_, ?_, ?_, hvs.occ_of_dead, ?_, ?_⟩
  · intro a b hda hqa
    by_cases hac : a = cur
    · subst hac; simp only [updateFun_self, Option.some.injEq] at hqa; subst hqa; simp
    · simp only [updateFun_ne _ _ hac] at hqa; simp only [updateFun_ne _ _ hac]
      exact hvs.m_live_some a b hda hqa
  · intro a hda hqa
    have hac : a ≠ cur := fun h => by subst h; simp at hqa
    simp only [updateFun_ne _ _ hac] at hqa
    simp only [updateFun_ne _ _ hac]
    exact hvs.m_live_none a hda hqa
  · intro a hda
    have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
    simp only [updateFun_ne _ _ hac]; exact hvs.m_dead_nodup a hda
  · intro a v hda hv
    have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
    simp only [updateFun_ne _ _ hac] at hv; exact hvs.m_dead_closed a v hda hv
  · intro a b hda hqa
    by_cases hac : a = cur
    · subst hac; exact hocc_cur
    · simp only [updateFun_ne _ _ hac] at hqa; exact hvs.occ_of_live_some a b hda hqa
  · intro r₀ hro
    have hM : prodList (finList n) (fun a => if dead a then (aM' a).length else 1) =
        prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) := by
      apply prodList_congr; intro a _
      by_cases hda : dead a = true
      · have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
        simp [hda, aM', hac]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        simp [hdaf]
    have hT : prodList (finList n) (fun a => if dead a then (aT' a).length else 1) =
        prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1) := by
      apply prodList_congr; intro a _
      by_cases hda : dead a = true
      · have hac : a ≠ cur := fun h => by subst h; rw [hd_cur] at hda; contradiction
        simp [hda, aT', hac]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        simp [hdaf]
    rw [hM, hT]
    exact hvs.dead_prod_eq r₀ hro

def failAllowedT {n : Nat} (dead : Fin n → Bool) (allowed_T : Fin n → List (Fin n))
    (cur : Fin n) : Option (Fin n) → Fin n → List (Fin n)
  | none => updateFun allowed_T cur [cur]
  | some _ => updateFun allowed_T cur ((finList n).filter dead)

def failRootOpt {n : Nat} (cur : Fin n) : Option (Fin n) → Option (Fin n)
  | none => some cur
  | some r₀ => some r₀

theorem validDualState_fail {n : Nat} {occ : Fin n → Bool} {q : Fin n → Option (Fin n)}
    {dead : Fin n → Bool} {allowed_M allowed_T : Fin n → List (Fin n)}
    {root_opt : Option (Fin n)}
    (hvs : ValidDualState n occ q dead allowed_M allowed_T root_opt)
    {cur : Fin n} (hocc_cur : occ cur = true) (hd_cur : dead cur = false)
    (hq_cur : q cur = none) :
    let dead' := fun a => dead a || decide (rootOf q a = cur)
    let q' := fun a => if rootOf q a = cur then none else q a
    let allowed_M' := updateFun allowed_M cur ((finList n).filter dead')
    let allowed_T' := failAllowedT dead allowed_T cur root_opt
    let root_opt' := failRootOpt cur root_opt
    ValidDualState n occ q' dead' allowed_M' allowed_T' root_opt' := by
  intro dead' q' allowed_M' allowed_T' root_opt'
  have hdead_ro_ne : ∀ a : Fin n, dead a = true → rootOf q a ≠ cur := by
    intro a hda heq
    have hqa : q a = none := by
      cases hc : q a with
      | none => rfl
      | some b => exfalso; have := (hvs.tree_ok.live_edges_ok a b hc).1; rw [hda] at this; contradiction
    rw [rootOf_self q hqa] at heq
    subst heq; rw [hda] at hd_cur; contradiction
  have hcur_dead' : dead' cur = true := by
    dsimp [dead']; simp [rootOf_self q hq_cur]
  have hcomp_some : ∀ a : Fin n, dead a = false → rootOf q a = cur → a ≠ cur →
      ∃ b : Fin n, q a = some b ∧ dead b = false ∧ rootOf q b = cur ∧
        allowed_M a = [b] ∧ allowed_T a = [b] := by
    intro a hda hro hne
    cases hqa : q a with
    | none => exfalso; rw [rootOf_self q hqa] at hro; exact hne hro
    | some b =>
      refine ⟨b, rfl, (hvs.tree_ok.live_edges_ok a b hqa).2,
        (rootOf_step hvs.tree_ok.acyclic hqa).symm.trans hro,
        hvs.m_live_some a b hda hqa, hvs.tree_ok.allowed_live_some a b hda hqa⟩
  have htree' : ValidTreeState n q' dead' allowed_T' root_opt' := by
    refine ⟨qAcyclic_clear_comp hvs.tree_ok.acyclic cur, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hro : rootOf q a = cur
      · simp [q', hro] at hab
      · simp only [q', hro, ite_false] at hab
        have hlive := hvs.tree_ok.live_edges_ok a b hab
        have hro_b : rootOf q b ≠ cur := by
          rw [← rootOf_step hvs.tree_ok.acyclic hab]; exact hro
        refine ⟨?_, ?_⟩
        · dsimp [dead']; simp [hlive.1, hro]
        · dsimp [dead']; simp [hlive.2, hro_b]
    · intro a b hda' hqa'
      have hda : dead a = false := by
        cases hc : dead a with
        | false => rfl
        | true =>
          exfalso
          have ht' : dead' a = true := by dsimp [dead']; simp [hc]
          rw [ht'] at hda'; contradiction
      have hro : rootOf q a ≠ cur := by
        intro h
        have ht' : dead' a = true := by dsimp [dead']; simp [h]
        rw [ht'] at hda'; contradiction
      have hac : a ≠ cur := fun h => hro (by rw [h]; exact rootOf_self q hq_cur)
      simp only [q', hro, ite_false] at hqa'
      have hT_eq : allowed_T' a = allowed_T a := by
        cases hro_opt : root_opt with
        | none => simp [allowed_T', failAllowedT, hro_opt, hac]
        | some _ => simp [allowed_T', failAllowedT, hro_opt, hac]
      rw [hT_eq]
      exact hvs.tree_ok.allowed_live_some a b hda hqa'
    · intro a hda' hqa'
      have hda : dead a = false := by
        cases hc : dead a with
        | false => rfl
        | true =>
          exfalso
          have ht' : dead' a = true := by dsimp [dead']; simp [hc]
          rw [ht'] at hda'; contradiction
      have hro : rootOf q a ≠ cur := by
        intro h
        have ht' : dead' a = true := by dsimp [dead']; simp [h]
        rw [ht'] at hda'; contradiction
      have hac : a ≠ cur := fun h => hro (by rw [h]; exact rootOf_self q hq_cur)
      simp only [q', hro, ite_false] at hqa'
      have hT_eq : allowed_T' a = allowed_T a := by
        cases hro_opt : root_opt with
        | none => simp [allowed_T', failAllowedT, hro_opt, hac]
        | some _ => simp [allowed_T', failAllowedT, hro_opt, hac]
      rw [hT_eq]
      exact hvs.tree_ok.allowed_live_none a hda hqa'
    · intro a hda'
      by_cases hac : a = cur
      · subst hac
        cases hro_opt : root_opt with
        | none => simp [allowed_T', failAllowedT, hro_opt]
        | some _ => simp [allowed_T', failAllowedT, hro_opt]; exact nodup_filter (finList n) (nodup_finList n) dead
      · have hT_eq : allowed_T' a = allowed_T a := by
          cases hro_opt : root_opt with
          | none => simp [allowed_T', failAllowedT, hro_opt, hac]
          | some _ => simp [allowed_T', failAllowedT, hro_opt, hac]
        rw [hT_eq]
        by_cases hda : dead a = true
        · exact hvs.tree_ok.allowed_dead_nodup a hda
        · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
          have hro : rootOf q a = cur := by
            dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
          obtain ⟨b, _, _, _, _, hT_b⟩ := hcomp_some a hdaf hro hac
          rw [hT_b]; simp
    · intro a v hda' hv
      by_cases hac : a = cur
      · subst hac
        cases hro_opt : root_opt with
        | none =>
          simp [allowed_T', failAllowedT, hro_opt] at hv
          subst hv; exact hcur_dead'
        | some _ =>
          simp [allowed_T', failAllowedT, hro_opt] at hv
          dsimp [dead']; simp [hv.2]
      · have hT_eq : allowed_T' a = allowed_T a := by
          cases hro_opt : root_opt with
          | none => simp [allowed_T', failAllowedT, hro_opt, hac]
          | some _ => simp [allowed_T', failAllowedT, hro_opt, hac]
        rw [hT_eq] at hv
        by_cases hda : dead a = true
        · dsimp [dead']; simp [hvs.tree_ok.allowed_dead_closed a v hda hv]
        · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
          have hro : rootOf q a = cur := by
            dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
          obtain ⟨b, _, hdb, hro_b, _, hT_b⟩ := hcomp_some a hdaf hro hac
          rw [hT_b, List.mem_singleton] at hv; subst hv
          dsimp [dead']; simp [hro_b]
    · intro hnone
      cases hro_opt : root_opt <;> simp [root_opt', failRootOpt, hro_opt] at hnone
    · intro r₀' hr₀'
      cases hro_opt : root_opt with
      | none =>
        simp only [root_opt', failRootOpt, hro_opt, Option.some.injEq] at hr₀'
        subst hr₀'
        have hall_df : ∀ x, dead x = false := hvs.tree_ok.dead_empty_of_none hro_opt
        refine ⟨hcur_dead', by simp [allowed_T', failAllowedT, hro_opt], fun p hp a hda' => ?_⟩
        let p' : Fin n → Fin n := fun x =>
          if dead' x then p x else match q x with | some d => d | none => cur
        have hp'q : ∀ c d : Fin n, q c = some d → p' c = d := by
          intro c d hcd
          by_cases hdc' : dead' c = true
          · have hro_c : rootOf q c = cur := by
              dsimp [dead'] at hdc'; simp only [hall_df c, Bool.false_or, decide_eq_true_eq] at hdc'; exact hdc'
            have hcc : c ≠ cur := fun h => by subst h; rw [hq_cur] at hcd; contradiction
            have hmem := hp c hdc'
            simp only [allowed_T', failAllowedT, hro_opt, updateFun_ne _ _ hcc] at hmem
            rw [hvs.tree_ok.allowed_live_some c d (hall_df c) hcd, List.mem_singleton] at hmem
            simp [p', hdc', hmem]
          · have hdcf : dead' c = false := by cases hc : dead' c <;> simp_all
            simp [p', hdcf, hcd]
        have hp'_cur : p' cur = cur := by
          have hmem := hp cur hcur_dead'
          simp [allowed_T', failAllowedT, hro_opt] at hmem
          simp [p', hcur_dead', hmem]
        have hex : ∀ b : Fin n, ∃ T, iterate p' T b = cur := by
          intro b
          obtain ⟨t₀, _, ht₀, _⟩ := q_reaches_rootOf hvs.tree_ok.acyclic hp'q b
          by_cases hro_b : rootOf q b = cur
          · exact ⟨t₀, ht₀.trans hro_b⟩
          · refine ⟨t₀ + 1, ?_⟩
            rw [iterate_succ, ht₀]
            have hqb : q (rootOf q b) = none := q_rootOf hvs.tree_ok.acyclic b
            have hdb' : dead' (rootOf q b) = false := by
              dsimp [dead']; rw [rootOf_self q hqb]; simp [hall_df _, hro_b]
            simp [p', hdb', hqb]
        have hn_p' := reaches_fixed_in_n p' cur hp'_cur a (hex a)
        have hagree : ∀ t : Nat, iterate p t a = iterate p' t a ∧ dead' (iterate p t a) = true := by
          intro t
          induction t with
          | zero => exact ⟨rfl, hda'⟩
          | succ t iht =>
            rw [iterate_succ, iterate_succ, ← iht.1]
            have hstep : p (iterate p t a) = p' (iterate p t a) := by
              simp [p', iht.2]
            rw [← hstep]
            refine ⟨rfl, ?_⟩
            have hmem := hp _ iht.2
            by_cases htc : iterate p t a = cur
            · rw [htc] at hmem ⊢; simp [allowed_T', failAllowedT, hro_opt] at hmem; rw [hmem]; exact hcur_dead'
            · simp only [allowed_T', failAllowedT, hro_opt, updateFun_ne _ _ htc] at hmem
              have hdf := hall_df (iterate p t a)
              have hro_t : rootOf q (iterate p t a) = cur := by
                have h := iht.2; dsimp [dead'] at h; simp only [hdf, Bool.false_or, decide_eq_true_eq] at h; exact h
              obtain ⟨b, _, _, hro_b, _, hT_b⟩ := hcomp_some _ hdf hro_t htc
              rw [hT_b, List.mem_singleton] at hmem
              rw [hmem]; dsimp [dead']; simp [hro_b]
        exact (hagree n).1.trans hn_p'
      | some r₀ =>
        simp only [root_opt', failRootOpt, hro_opt, Option.some.injEq] at hr₀'
        subst hr₀'
        have hspec := hvs.tree_ok.root_of_some r₀ hro_opt
        have hrc : r₀ ≠ cur := fun h => by subst h; rw [hd_cur] at hspec; exact absurd hspec.1 Bool.false_ne_true
        have hdr0' : dead' r₀ = true := by dsimp [dead']; simp [hspec.1]
        have haT_r0 : allowed_T' r₀ = [r₀] := by simp [allowed_T', failAllowedT, hro_opt, hrc, hspec.2.1]
        refine ⟨hdr0', haT_r0, fun p hp a hda' => ?_⟩
        let p' : Fin n → Fin n := fun x => if dead' x then p x else r₀
        have hp_dead_eq : ∀ x, dead x = true → p x ∈ allowed_T x := by
          intro x hdx
          have hxc : x ≠ cur := fun h => by subst h; rw [hd_cur] at hdx; contradiction
          have hdx' : dead' x = true := by dsimp [dead']; simp [hdx]
          have hmem := hp x hdx'
          simp only [allowed_T', failAllowedT, hro_opt, updateFun_ne _ _ hxc] at hmem
          exact hmem
        have hp'_dead : ∀ x, dead x = true → iterate p' n x = r₀ := by
          intro x hdx
          have hagree_d : ∀ t : Nat, iterate p' t x = iterate p t x ∧ dead (iterate p t x) = true := by
            intro t
            induction t with
            | zero => exact ⟨rfl, hdx⟩
            | succ t iht =>
              rw [iterate_succ, iterate_succ, iht.1]
              have hdt' : dead' (iterate p t x) = true := by dsimp [dead']; simp [iht.2]
              have hstep : p' (iterate p t x) = p (iterate p t x) := by simp [p', hdt']
              rw [hstep]
              refine ⟨rfl, hvs.tree_ok.allowed_dead_closed _ _ iht.2 (hp_dead_eq _ iht.2)⟩
          rw [(hagree_d n).1]
          exact hspec.2.2 p hp_dead_eq x hdx
        have hp'_r0 : p' r₀ = r₀ := by
          have hmem := hp r₀ hdr0'; rw [haT_r0, List.mem_singleton] at hmem; simp [p', hdr0', hmem]
        let p'' : Fin n → Fin n := fun x =>
          if dead x = false ∧ rootOf q x = cur then p x else qStep q x
        have hp''q : ∀ c d : Fin n, q c = some d → p'' c = d := by
          intro c d hcd
          have hdc := (hvs.tree_ok.live_edges_ok c d hcd).1
          by_cases hrc : rootOf q c = cur
          · have hcc : c ≠ cur := fun h => by subst h; rw [hq_cur] at hcd; contradiction
            have hdc' : dead' c = true := by dsimp [dead']; simp [hrc]
            have hmem := hp c hdc'
            simp only [allowed_T', failAllowedT, hro_opt, updateFun_ne _ _ hcc] at hmem
            rw [hvs.tree_ok.allowed_live_some c d hdc hcd, List.mem_singleton] at hmem
            simp [p'', hdc, hrc, hmem]
          · simp [p'', hrc, qStep, hcd]
        have hex : ∀ b : Fin n, ∃ T, iterate p' T b = r₀ := by
          intro b
          by_cases hdb : dead b = true
          · exact ⟨n, hp'_dead b hdb⟩
          · have hdbf : dead b = false := by cases hc : dead b <;> simp_all
            by_cases hro_b : rootOf q b = cur
            · obtain ⟨t₀, _, ht₀, ht₀_q⟩ := q_reaches_rootOf hvs.tree_ok.acyclic hp''q b
              rw [hro_b] at ht₀
              have hros_all : ∀ s ≤ t₀, rootOf q (iterate p'' s b) = cur := by
                intro s hs
                induction s with
                | zero => exact hro_b
                | succ s' ihs' =>
                  rw [iterate_succ]
                  obtain ⟨d', hd'⟩ := ht₀_q s' (by omega)
                  rw [hp''q _ _ hd']
                  exact (rootOf_step hvs.tree_ok.acyclic hd').symm.trans (ihs' (by omega))
              have hagree_p' : ∀ s ≤ t₀, iterate p' s b = iterate p'' s b := by
                intro s hs
                induction s with
                | zero => rfl
                | succ s ihs =>
                  rw [iterate_succ, iterate_succ, ihs (by omega)]
                  obtain ⟨d, hd⟩ := ht₀_q s (by omega)
                  have hds := (hvs.tree_ok.live_edges_ok _ _ hd).1
                  have hros := hros_all s (by omega)
                  have hds' : dead' (iterate p'' s b) = true := by dsimp [dead']; simp [hros]
                  simp [p', p'', hds', hds, hros]
              have hcur_eq : iterate p' t₀ b = cur := (hagree_p' t₀ (Nat.le_refl t₀)).trans ht₀
              have hp_cur_mem := hp cur hcur_dead'
              simp only [allowed_T', failAllowedT, hro_opt, updateFun_self, List.mem_filter] at hp_cur_mem
              have hd_pcur : dead (p cur) = true := hp_cur_mem.2
              refine ⟨n + (t₀ + 1), ?_⟩
              rw [iterate_add, iterate_succ, hcur_eq]
              have hstep_c : p' cur = p cur := by simp [p', hcur_dead']
              rw [hstep_c]
              exact hp'_dead (p cur) hd_pcur
            · have hdb' : dead' b = false := by dsimp [dead']; simp [hdbf, hro_b]
              exact ⟨1, by simp [iterate, p', hdb']⟩
        have hn_p' := reaches_fixed_in_n p' r₀ hp'_r0 a (hex a)
        have hagree : ∀ t : Nat, iterate p t a = iterate p' t a ∧ dead' (iterate p t a) = true := by
          intro t
          induction t with
          | zero => exact ⟨rfl, hda'⟩
          | succ t iht =>
            rw [iterate_succ, iterate_succ, ← iht.1]
            have hstep : p (iterate p t a) = p' (iterate p t a) := by simp [p', iht.2]
            rw [← hstep]
            refine ⟨rfl, ?_⟩
            have hmem := hp _ iht.2
            by_cases htc : iterate p t a = cur
            · rw [htc] at hmem ⊢
              simp only [allowed_T', failAllowedT, hro_opt, updateFun_self, List.mem_filter] at hmem
              dsimp [dead']; simp [hmem.2]
            · simp only [allowed_T', failAllowedT, hro_opt, updateFun_ne _ _ htc] at hmem
              by_cases hdt : dead (iterate p t a) = true
              · dsimp [dead']; simp [hvs.tree_ok.allowed_dead_closed _ _ hdt hmem]
              · have hdtf : dead (iterate p t a) = false := by cases hc : dead (iterate p t a) <;> simp_all
                have hro_t : rootOf q (iterate p t a) = cur := by
                  have h := iht.2; dsimp [dead'] at h; simp only [hdtf, Bool.false_or, decide_eq_true_eq] at h; exact h
                obtain ⟨b, _, _, hro_b, _, hT_b⟩ := hcomp_some _ hdtf hro_t htc
                rw [hT_b, List.mem_singleton] at hmem
                rw [hmem]; dsimp [dead']; simp [hro_b]
        exact (hagree n).1.trans hn_p'
  refine ⟨htree', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hda' hqa'
    have hda : dead a = false := by
      cases hc : dead a with
      | false => rfl
      | true =>
        exfalso
        have ht' : dead' a = true := by dsimp [dead']; simp [hc]
        rw [ht'] at hda'; contradiction
    have hro : rootOf q a ≠ cur := by
      intro h
      have ht' : dead' a = true := by dsimp [dead']; simp [h]
      rw [ht'] at hda'; contradiction
    have hac : a ≠ cur := fun h => hro (by rw [h]; exact rootOf_self q hq_cur)
    simp only [q', hro, ite_false] at hqa'
    simp only [allowed_M', updateFun_ne _ _ hac]
    exact hvs.m_live_some a b hda hqa'
  · intro a hda' hqa'
    have hda : dead a = false := by
      cases hc : dead a with
      | false => rfl
      | true =>
        exfalso
        have ht' : dead' a = true := by dsimp [dead']; simp [hc]
        rw [ht'] at hda'; contradiction
    have hro : rootOf q a ≠ cur := by
      intro h
      have ht' : dead' a = true := by dsimp [dead']; simp [h]
      rw [ht'] at hda'; contradiction
    have hac : a ≠ cur := fun h => hro (by rw [h]; exact rootOf_self q hq_cur)
    simp only [q', hro, ite_false] at hqa'
    simp only [allowed_M', updateFun_ne _ _ hac]
    exact hvs.m_live_none a hda hqa'
  · intro a hda'
    by_cases hac : a = cur
    · subst hac; simp only [allowed_M', updateFun_self]; exact nodup_filter (finList n) (nodup_finList n) dead'
    · simp only [allowed_M', updateFun_ne _ _ hac]
      by_cases hda : dead a = true
      · exact hvs.m_dead_nodup a hda
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        have hro : rootOf q a = cur := by
          dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
        obtain ⟨b, _, _, _, hM_b, _⟩ := hcomp_some a hdaf hro hac
        rw [hM_b]; simp
  · intro a v hda' hv
    by_cases hac : a = cur
    · subst hac; simp only [allowed_M', updateFun_self, List.mem_filter] at hv; exact hv.2
    · simp only [allowed_M', updateFun_ne _ _ hac] at hv
      by_cases hda : dead a = true
      · dsimp [dead']; simp [hvs.m_dead_closed a v hda hv]
      · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
        have hro : rootOf q a = cur := by
          dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
        obtain ⟨b, _, _, hro_b, hM_b, _⟩ := hcomp_some a hdaf hro hac
        rw [hM_b, List.mem_singleton] at hv; subst hv
        dsimp [dead']; simp [hro_b]
  · intro a hda'
    by_cases hda : dead a = true
    · exact hvs.occ_of_dead a hda
    · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
      have hro : rootOf q a = cur := by
        dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
      by_cases hac : a = cur
      · subst hac; exact hocc_cur
      · obtain ⟨b, hqa, _, _, _, _⟩ := hcomp_some a hdaf hro hac
        exact hvs.occ_of_live_some a b hdaf hqa
  · intro a b hda' hqa'
    have hda : dead a = false := by
      cases hc : dead a with
      | false => rfl
      | true =>
        exfalso
        have ht' : dead' a = true := by dsimp [dead']; simp [hc]
        rw [ht'] at hda'; contradiction
    have hro : rootOf q a ≠ cur := by
      intro h
      have ht' : dead' a = true := by dsimp [dead']; simp [h]
      rw [ht'] at hda'; contradiction
    simp only [q', hro, ite_false] at hqa'
    exact hvs.occ_of_live_some a b hda hqa'
  · intro r₀' hr₀'
    have hmul_M : prodList (finList n) (fun a => if dead' a then (allowed_M' a).length else 1) =
        prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) * countTrue dead' := by
      have h1 : prodList (finList n) (fun a => if dead' a then (allowed_M' a).length else 1) =
          prodList (finList n) (fun a =>
            if a = cur then (if dead a then (allowed_M a).length else 1) * countTrue dead'
            else (if dead a then (allowed_M a).length else 1)) := by
        apply prodList_congr; intro a _
        by_cases hac : a = cur
        · subst hac
          simp only [ite_true, hcur_dead', hd_cur, Bool.false_eq_true, ite_false, Nat.one_mul,
            allowed_M', updateFun_self, length_filter_finList]
        · simp only [hac, ite_false, allowed_M', updateFun_ne _ _ hac]
          by_cases hda : dead a = true
          · have hda' : dead' a = true := by dsimp [dead']; simp [hda]
            simp [hda, hda']
          · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
            by_cases hro : rootOf q a = cur
            · have hda' : dead' a = true := by dsimp [dead']; simp [hro]
              obtain ⟨b, _, _, _, hM_b, _⟩ := hcomp_some a hdaf hro hac
              simp [hdaf, hda', hM_b]
            · have hda' : dead' a = false := by dsimp [dead']; simp [hdaf, hro]
              simp [hdaf, hda']
      rw [h1]
      exact prodList_mul_at (finList n) (nodup_finList n) cur (mem_finList cur)
        (fun a => if dead a then (allowed_M a).length else 1) (countTrue dead')
    have hmul_T : prodList (finList n) (fun a => if dead' a then (allowed_T' a).length else 1) =
        prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1) *
          (if root_opt.isNone then 1 else countTrue dead) := by
      have h1 : prodList (finList n) (fun a => if dead' a then (allowed_T' a).length else 1) =
          prodList (finList n) (fun a =>
            if a = cur then (if dead a then (allowed_T a).length else 1) *
              (if root_opt.isNone then 1 else countTrue dead)
            else (if dead a then (allowed_T a).length else 1)) := by
        apply prodList_congr; intro a _
        by_cases hac : a = cur
        · subst hac
          simp only [ite_true, hcur_dead', hd_cur, Bool.false_eq_true, ite_false, Nat.one_mul]
          cases hro_opt : root_opt with
          | none => simp [allowed_T', failAllowedT, hro_opt]
          | some r₀ => simp [allowed_T', failAllowedT, hro_opt, length_filter_finList]
        · have hT_eq : allowed_T' a = allowed_T a := by
            cases hro_opt : root_opt <;> simp [allowed_T', failAllowedT, hro_opt, hac]
          simp only [hac, ite_false, hT_eq]
          by_cases hda : dead a = true
          · have hda' : dead' a = true := by dsimp [dead']; simp [hda]
            simp [hda, hda']
          · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
            by_cases hro : rootOf q a = cur
            · have hda' : dead' a = true := by dsimp [dead']; simp [hro]
              obtain ⟨b, _, _, _, _, hT_b⟩ := hcomp_some a hdaf hro hac
              simp [hdaf, hda', hT_b]
            · have hda' : dead' a = false := by dsimp [dead']; simp [hdaf, hro]
              simp [hdaf, hda']
      rw [h1]
      exact prodList_mul_at (finList n) (nodup_finList n) cur (mem_finList cur)
        (fun a => if dead a then (allowed_T a).length else 1) _
    rw [hmul_M, hmul_T]
    cases hro_opt : root_opt with
    | none =>
      have hdm1 : prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) = 1 := by
        have h1 : prodList (finList n) (fun a => if dead a then (allowed_M a).length else 1) =
            prodList (finList n) (fun _ => 1) := by
          apply prodList_congr; intro a _; simp [hvs.tree_ok.dead_empty_of_none hro_opt a]
        rw [h1, prodList_const, Nat.one_pow]
      have hdt1 : prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1) = 1 := by
        have h1 : prodList (finList n) (fun a => if dead a then (allowed_T a).length else 1) =
            prodList (finList n) (fun _ => 1) := by
          apply prodList_congr; intro a _; simp [hvs.tree_ok.dead_empty_of_none hro_opt a]
        rw [h1, prodList_const, Nat.one_pow]
      simp [hdm1, hdt1]
    | some r₀ =>
      simp [hvs.dead_prod_eq r₀ hro_opt]

-- Block 4C: Walk & Sequence Distributional Equivalence

theorem walk_dual_step {n : Nat} (hn : 0 < n) (xs : List (Fin n))
    (ih_xs : ∀ (occ : Fin n → Bool) (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
      (allowed_M allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n)),
      ValidDualState n occ q dead allowed_M allowed_T root_opt →
      ∀ (w : List (Option (Fin n × Nat)) → Nat),
      sumMapsGen n n hn allowed_M (fun f => w (parkSeqAux f occ xs).1) =
        n * sumMapsGen n n hn allowed_T (fun p => if isRootedTree p then w (parkSeqAux p occ xs).1 else 0))
    (fuel disp : Nat) (hsum : disp + fuel = n)
    (occ : Fin n → Bool) (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
    (allowed_M allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n))
    (hvs : ValidDualState n occ q dead allowed_M allowed_T root_opt)
    (x cur : Fin n)
    (hpath : iterate (qStep q) disp x = cur ∧
      ∀ t < disp, ∃ d, q (iterate (qStep q) t x) = some d ∧ occ (iterate (qStep q) t x) = true)
    (w : List (Option (Fin n × Nat)) → Nat) :
    sumMapsGen n n hn allowed_M (fun f =>
      let res := walkStep f occ cur fuel disp
      let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
      w (res :: (parkSeqAux f occ' xs).1)) =
      n * sumMapsGen n n hn allowed_T (fun p =>
        if isRootedTree p then
          let res := walkStep p occ cur fuel disp
          let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
          w (res :: (parkSeqAux p occ' xs).1)
        else 0) := by
  induction fuel generalizing disp q allowed_M allowed_T cur with
  | zero =>
    exfalso
    have hdisp_n : disp = n := by omega
    rw [hdisp_n] at hpath
    obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ := fin_pigeonhole (fun t : Fin (n + 1) => iterate (qStep q) t.val x)
    have hcycle : ∀ m : Nat, ∃ s < t₂.val, iterate (qStep q) m x = iterate (qStep q) s x := by
      apply strong_nat_ind
      intro m ihm
      by_cases hm : m < t₂.val
      · exact ⟨m, hm, rfl⟩
      · have hdiff : m - (t₂.val - t₁.val) < m := by omega
        have s1 : m = (m - t₂.val) + t₂.val := by omega
        have s2 : m - (t₂.val - t₁.val) = (m - t₂.val) + t₁.val := by omega
        have heq : iterate (qStep q) m x = iterate (qStep q) (m - (t₂.val - t₁.val)) x := by
          calc iterate (qStep q) m x
            _ = iterate (qStep q) ((m - t₂.val) + t₂.val) x := by rw [← s1]
            _ = iterate (qStep q) (m - t₂.val) (iterate (qStep q) t₂.val x) := iterate_add (qStep q) (m - t₂.val) t₂.val x
            _ = iterate (qStep q) (m - t₂.val) (iterate (qStep q) t₁.val x) := by rw [← ht_eq]
            _ = iterate (qStep q) ((m - t₂.val) + t₁.val) x := (iterate_add (qStep q) (m - t₂.val) t₁.val x).symm
            _ = iterate (qStep q) (m - (t₂.val - t₁.val)) x := by rw [← s2]
        obtain ⟨s, hs_lt, hs_eq⟩ := ihm _ hdiff
        exact ⟨s, hs_lt, heq.trans hs_eq⟩
    obtain ⟨s, hs_lt, hs_eq⟩ := hcycle n
    have hs_n : s < n := by have := t₂.isLt; omega
    obtain ⟨d, hd, _⟩ := hpath.2 s hs_n
    have hq_n := hvs.tree_ok.acyclic x
    rw [hs_eq, hd] at hq_n; contradiction
  | succ fuel' ih =>
    by_cases hocc : occ cur = false
    · have hstep_eq : ∀ g : Fin n → Fin n,
          walkStep g occ cur (fuel' + 1) disp = some (cur, disp) := by
        intro g; simp [walkStep, hocc]
      have hlhs : sumMapsGen n n hn allowed_M (fun f =>
          let res := walkStep f occ cur (fuel' + 1) disp
          let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
          w (res :: (parkSeqAux f occ' xs).1)) =
          sumMapsGen n n hn allowed_M (fun f =>
            w (some (cur, disp) :: (parkSeqAux f (updateBool occ cur true) xs).1)) := by
        apply sumMapsGen_congr hn; intro f _; simp [hstep_eq f]
      have hrhs : sumMapsGen n n hn allowed_T (fun p =>
          if isRootedTree p then
            let res := walkStep p occ cur (fuel' + 1) disp
            let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
            w (res :: (parkSeqAux p occ' xs).1)
          else 0) =
          sumMapsGen n n hn allowed_T (fun p =>
            if isRootedTree p then
              w (some (cur, disp) :: (parkSeqAux p (updateBool occ cur true) xs).1)
            else 0) := by
        apply sumMapsGen_congr hn; intro p _; simp [hstep_eq p]
      rw [hlhs, hrhs]
      exact ih_xs (updateBool occ cur true) q dead allowed_M allowed_T root_opt
        (validDualState_occ hvs cur) (fun rest => w (some (cur, disp) :: rest))
    · have hocc_t : occ cur = true := by cases hc : occ cur <;> simp_all
      by_cases hdead : dead cur = true
      · have hclosed_M : ∀ f : Fin n → Fin n, (∀ a, f a ∈ allowed_M a) →
            ∀ a, dead a = true → dead (f a) = true :=
          fun f hf a ha => hvs.m_dead_closed a (f a) ha (hf a)
        have hclosed_T : ∀ p : Fin n → Fin n, (∀ a, p a ∈ allowed_T a) →
            ∀ a, dead a = true → dead (p a) = true :=
          fun p hp a ha => hvs.tree_ok.allowed_dead_closed a (p a) ha (hp a)
        have hlhs : sumMapsGen n n hn allowed_M (fun f =>
            let res := walkStep f occ cur (fuel' + 1) disp
            let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
            w (res :: (parkSeqAux f occ' xs).1)) =
            sumMapsGen n n hn allowed_M (fun f => w (none :: (parkSeqAux f occ xs).1)) := by
          apply sumMapsGen_congr hn; intro f hf
          have hnone := walkStep_dead_none f occ dead (hclosed_M f hf) hvs.occ_of_dead cur hdead (fuel' + 1) disp
          simp [hnone]
        have hrhs : sumMapsGen n n hn allowed_T (fun p =>
            if isRootedTree p then
              let res := walkStep p occ cur (fuel' + 1) disp
              let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
              w (res :: (parkSeqAux p occ' xs).1)
            else 0) =
            sumMapsGen n n hn allowed_T (fun p =>
              if isRootedTree p then w (none :: (parkSeqAux p occ xs).1) else 0) := by
          apply sumMapsGen_congr hn; intro p hp
          have hnone := walkStep_dead_none p occ dead (hclosed_T p hp) hvs.occ_of_dead cur hdead (fuel' + 1) disp
          simp [hnone]
        rw [hlhs, hrhs]
        exact ih_xs occ q dead allowed_M allowed_T root_opt hvs (fun rest => w (none :: rest))
      · have hd_cur : dead cur = false := by cases hc : dead cur <;> simp_all
        cases hq_cur : q cur with
        | some nxt =>
          have hlhs : sumMapsGen n n hn allowed_M (fun f =>
              let res := walkStep f occ cur (fuel' + 1) disp
              let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
              w (res :: (parkSeqAux f occ' xs).1)) =
              sumMapsGen n n hn allowed_M (fun f =>
                let res := walkStep f occ nxt fuel' (disp + 1)
                let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                w (res :: (parkSeqAux f occ' xs).1)) := by
            apply sumMapsGen_congr hn; intro f hf
            have hfc : f cur = nxt := by
              have hmem := hf cur
              rw [hvs.m_live_some cur nxt hd_cur hq_cur, List.mem_singleton] at hmem
              exact hmem
            simp only [walkStep, hocc_t, ite_true, hfc]
          have hrhs : sumMapsGen n n hn allowed_T (fun p =>
              if isRootedTree p then
                let res := walkStep p occ cur (fuel' + 1) disp
                let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                w (res :: (parkSeqAux p occ' xs).1)
              else 0) =
              sumMapsGen n n hn allowed_T (fun p =>
                if isRootedTree p then
                  let res := walkStep p occ nxt fuel' (disp + 1)
                  let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                  w (res :: (parkSeqAux p occ' xs).1)
                else 0) := by
            apply sumMapsGen_congr hn; intro p hp
            have hpc : p cur = nxt := by
              have hmem := hp cur
              rw [hvs.tree_ok.allowed_live_some cur nxt hd_cur hq_cur, List.mem_singleton] at hmem
              exact hmem
            simp only [walkStep, hocc_t, ite_true, hpc]
          rw [hlhs, hrhs]
          have hpath' : iterate (qStep q) (disp + 1) x = nxt ∧
              ∀ t < disp + 1, ∃ d, q (iterate (qStep q) t x) = some d ∧ occ (iterate (qStep q) t x) = true := by
            refine ⟨?_, fun t ht => ?_⟩
            · rw [iterate_succ, hpath.1]; simp [qStep, hq_cur]
            · by_cases htd : t < disp
              · exact hpath.2 t htd
              · have hte : t = disp := by omega
                subst hte; rw [hpath.1]; exact ⟨nxt, hq_cur, hocc_t⟩
          exact ih (disp + 1) (by omega) q allowed_M allowed_T hvs nxt hpath'
        | none =>
          -- Peel coordinate `cur` on both `allowed_M` and `allowed_T`!
          have haM_cur : allowed_M cur = finList n := hvs.m_live_none cur hd_cur hq_cur
          have haT_cur : allowed_T cur = finList n := hvs.tree_ok.allowed_live_none cur hd_cur hq_cur
          let dead' : Fin n → Bool := fun a => dead a || decide (rootOf q a = cur)
          let q_fail : Fin n → Option (Fin n) := fun a => if rootOf q a = cur then none else q a
          let aM_fail := updateFun allowed_M cur ((finList n).filter dead')
          let aT_fail := failAllowedT dead allowed_T cur root_opt
          let ro_fail := failRootOpt cur root_opt
          have hvs_fail := validDualState_fail hvs hocc_t hd_cur hq_cur
          change ValidDualState n occ q_fail dead' aM_fail aT_fail ro_fail at hvs_fail
          let FM : Fin n → Nat := fun y =>
            sumMapsGen n n hn (updateFun allowed_M cur [y]) (fun f =>
              let res := walkStep f occ cur (fuel' + 1) disp
              let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
              w (res :: (parkSeqAux f occ' xs).1))
          let FT : Fin n → Nat := fun y =>
            sumMapsGen n n hn (updateFun allowed_T cur [y]) (fun p =>
              if isRootedTree p then
                let res := walkStep p occ cur (fuel' + 1) disp
                let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                w (res :: (parkSeqAux p occ' xs).1)
              else 0)
          have hpeel_M : sumMapsGen n n hn allowed_M (fun f =>
              let res := walkStep f occ cur (fuel' + 1) disp
              let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
              w (res :: (parkSeqAux f occ' xs).1)) =
              sumList (finList n) (fun y => if dead' y then FM y else 0) +
              sumList (finList n) (fun y => if !dead' y then FM y else 0) := by
            rw [sumMapsGen_peel hn allowed_M cur, haM_cur, ← sumList_add]
            apply sumList_congr; intro y _
            by_cases hy : dead' y = true
            · simp [hy]; rfl
            · simp [hy]; rfl
          have hpeel_T : sumMapsGen n n hn allowed_T (fun p =>
              if isRootedTree p then
                let res := walkStep p occ cur (fuel' + 1) disp
                let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                w (res :: (parkSeqAux p occ' xs).1)
              else 0) =
              sumList (finList n) (fun y => if dead' y then FT y else 0) +
              sumList (finList n) (fun y => if !dead' y then FT y else 0) := by
            rw [sumMapsGen_peel hn allowed_T cur, haT_cur, ← sumList_add]
            apply sumList_congr; intro y _
            by_cases hy : dead' y = true
            · simp [hy]; rfl
            · simp [hy]; rfl
          -- Helper: for `dead' y = true`, any `g` in `updateFun allowed cur [y]` (closed on `dead`) gives `walkStep = none`!
          have hdead'_none_M : ∀ y : Fin n, dead' y = true → ∀ f : Fin n → Fin n,
              (∀ a, f a ∈ updateFun allowed_M cur [y] a) →
              walkStep f occ cur (fuel' + 1) disp = none := by
            intro y hy f hf
            apply walkStep_dead_none f occ dead'
            · intro a hda'
              by_cases hac : a = cur
              · subst hac
                have hmem := hf a; simp only [updateFun_self, List.mem_singleton] at hmem
                rw [hmem]; exact hy
              · have hmem := hf a; simp only [updateFun_ne _ _ hac] at hmem
                by_cases hda : dead a = true
                · dsimp [dead']; simp [hvs.m_dead_closed a (f a) hda hmem]
                · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
                  have hro : rootOf q a = cur := by
                    dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
                  cases hqa : q a with
                  | none => exfalso; rw [rootOf_self q hqa] at hro; exact hac hro
                  | some b =>
                    rw [hvs.m_live_some a b hdaf hqa, List.mem_singleton] at hmem
                    rw [hmem]; dsimp [dead']; simp [(rootOf_step hvs.tree_ok.acyclic hqa).symm.trans hro]
            · exact hvs_fail.occ_of_dead
            · dsimp [dead']; simp [rootOf_self q hq_cur]
          have hfail_M : sumList (finList n) (fun y => if dead' y then FM y else 0) =
              sumMapsGen n n hn aM_fail (fun f => w (none :: (parkSeqAux f occ xs).1)) := by
            have hcon : sumList (finList n) (fun y => if dead' y then FM y else 0) =
                sumList (finList n) (fun y => if dead' y then
                  sumMapsGen n n hn (updateFun allowed_M cur [y]) (fun f => w (none :: (parkSeqAux f occ xs).1))
                  else 0) := by
              apply sumList_congr; intro y _
              by_cases hy : dead' y = true
              · simp only [hy, ite_true]
                dsimp [FM]
                apply sumMapsGen_congr hn; intro f hf
                simp [hdead'_none_M y hy f hf]
              · have hyf : dead' y = false := by cases hc : dead' y <;> simp_all
                simp [hyf]
            rw [hcon]
            have hpf := sumMapsGen_peel_filter hn allowed_M cur dead' (fun f => w (none :: (parkSeqAux f occ xs).1))
            rw [haM_cur] at hpf
            exact hpf
          have hfail_T : sumList (finList n) (fun y => if dead' y then FT y else 0) =
              sumMapsGen n n hn aT_fail (fun p => if isRootedTree p then w (none :: (parkSeqAux p occ xs).1) else 0) := by
            have hdead'_none_T : ∀ y : Fin n, dead' y = true → ∀ p : Fin n → Fin n,
                (∀ a, p a ∈ updateFun allowed_T cur [y] a) →
                walkStep p occ cur (fuel' + 1) disp = none := by
              intro y hy p hp
              apply walkStep_dead_none p occ dead'
              · intro a hda'
                by_cases hac : a = cur
                · subst hac
                  have hmem := hp a; simp only [updateFun_self, List.mem_singleton] at hmem
                  rw [hmem]; exact hy
                · have hmem := hp a; simp only [updateFun_ne _ _ hac] at hmem
                  by_cases hda : dead a = true
                  · dsimp [dead']; simp [hvs.tree_ok.allowed_dead_closed a (p a) hda hmem]
                  · have hdaf : dead a = false := by cases hc : dead a <;> simp_all
                    have hro : rootOf q a = cur := by
                      dsimp [dead'] at hda'; simp only [hdaf, Bool.false_or, decide_eq_true_eq] at hda'; exact hda'
                    cases hqa : q a with
                    | none => exfalso; rw [rootOf_self q hqa] at hro; exact hac hro
                    | some b =>
                      rw [hvs.tree_ok.allowed_live_some a b hdaf hqa, List.mem_singleton] at hmem
                      rw [hmem]; dsimp [dead']; simp [(rootOf_step hvs.tree_ok.acyclic hqa).symm.trans hro]
              · exact hvs_fail.occ_of_dead
              · dsimp [dead']; simp [rootOf_self q hq_cur]
            have hcycle_zero : ∀ y : Fin n, dead y = false → rootOf q y = cur → y ≠ cur → FT y = 0 := by
              intro y hdy hroy hne
              dsimp [FT]
              have hzero : sumMapsGen n n hn (updateFun allowed_T cur [y]) (fun p =>
                  if isRootedTree p = true then
                    let res := walkStep p occ cur (fuel' + 1) disp
                    let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                    w (res :: (parkSeqAux p occ' xs).1)
                  else 0) = sumMapsGen n n hn (updateFun allowed_T cur [y]) (fun _ => 0) := by
                apply sumMapsGen_congr hn; intro p hp
                have hpq : ∀ c d, q c = some d → p c = d := by
                  intro c d hcd
                  have hdc := (hvs.tree_ok.live_edges_ok c d hcd).1
                  have hcc : c ≠ cur := fun h => by subst h; rw [hq_cur] at hcd; contradiction
                  have hmem := hp c; simp only [updateFun_ne _ _ hcc] at hmem
                  rw [hvs.tree_ok.allowed_live_some c d hdc hcd, List.mem_singleton] at hmem
                  exact hmem
                have hpy : p cur = y := by have hmem := hp cur; simp at hmem; exact hmem
                have hnot : isRootedTree p = false :=
                  cycle_in_q_not_rootedTree hn q hvs.tree_ok.acyclic p hpq cur y hq_cur hpy hne hroy
                simp [hnot]
              rw [hzero]
              exact sumMapsAux_zero n (Nat.le_refl n) _ _
            cases hro_opt : root_opt with
            | none =>
              have hall_df : ∀ a, dead a = false := hvs.tree_ok.dead_empty_of_none hro_opt
              have hterms : ∀ y ∈ finList n, (if dead' y then FT y else 0) = if y = cur then FT cur else 0 := by
                intro y _
                by_cases hyc : y = cur
                · subst hyc; simp [dead', rootOf_self q hq_cur]
                · simp only [hyc, ite_false]
                  by_cases hy : dead' y = true
                  · simp only [hy, ite_true]
                    have hro : rootOf q y = cur := by
                      dsimp [dead'] at hy; simp only [hall_df y, Bool.false_or, decide_eq_true_eq] at hy; exact hy
                    exact hcycle_zero y (hall_df y) hro hyc
                  · have hyf : dead' y = false := by cases hc : dead' y <;> simp_all
                    simp [hyf]
              rw [sumList_congr (finList n) _ _ hterms]
              rw [sumList_ite_eq_unique (finList n) (nodup_finList n) cur (mem_finList cur) (FT cur)]
              dsimp [FT, aT_fail, failAllowedT]
              rw [hro_opt]
              apply sumMapsGen_congr hn; intro p hp
              have hcur_d' : dead' cur = true := by dsimp [dead']; simp [rootOf_self q hq_cur]
              simp [hdead'_none_T cur hcur_d' p hp]
            | some r₀ =>
              have hspec := hvs.tree_ok.root_of_some r₀ hro_opt
              have hrc : r₀ ≠ cur := fun h => by subst h; rw [hd_cur] at hspec; exact absurd hspec.1 Bool.false_ne_true
              have hcur_zero : FT cur = 0 := by
                dsimp [FT]
                have hzero : sumMapsGen n n hn (updateFun allowed_T cur [cur]) (fun p =>
                    if isRootedTree p = true then
                      let res := walkStep p occ cur (fuel' + 1) disp
                      let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                      w (res :: (parkSeqAux p occ' xs).1)
                    else 0) = sumMapsGen n n hn (updateFun allowed_T cur [cur]) (fun _ => 0) := by
                  apply sumMapsGen_congr hn; intro p hp
                  cases htp : isRootedTree p with
                  | false => rfl
                  | true =>
                    exfalso
                    unfold isRootedTree at htp
                    rw [List.any_eq_true] at htp
                    obtain ⟨i, _, hi⟩ := htp
                    have hpc : p cur = cur := by have hmem := hp cur; simp at hmem; exact hmem
                    have hpr0 : p r₀ = r₀ := by
                      have hmem := hp r₀; simp only [updateFun_ne _ _ hrc, hspec.2.1, List.mem_singleton] at hmem; exact hmem
                    have hreach_c : iterate p n cur = i := by
                      by_cases hci : cur = i
                      · subst hci; exact iterate_fixed hpc n
                      · have hsp := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp hi).2 cur
                        simp only [hci, ite_true, ite_false, Bool.true_and, decide_eq_true_eq] at hsp; exact hsp
                    have hreach_r : iterate p n r₀ = i := by
                      by_cases hri : r₀ = i
                      · subst hri; exact iterate_fixed hpr0 n
                      · have hsp := (all_finList_iff _).mp (Bool.and_eq_true _ _ |>.mp hi).2 r₀
                        simp only [hri, ite_true, ite_false, Bool.true_and, decide_eq_true_eq] at hsp; exact hsp
                    rw [iterate_fixed hpc n] at hreach_c
                    rw [iterate_fixed hpr0 n] at hreach_r
                    exact hrc (hreach_r.trans hreach_c.symm)
                rw [hzero]
                exact sumMapsAux_zero n (Nat.le_refl n) _ _
              have hterms : ∀ y ∈ finList n, (if dead' y then FT y else 0) =
                  if dead y then sumMapsGen n n hn (updateFun allowed_T cur [y])
                    (fun p => if isRootedTree p then w (none :: (parkSeqAux p occ xs).1) else 0) else 0 := by
                intro y _
                by_cases hdy : dead y = true
                · have hy' : dead' y = true := by dsimp [dead']; simp [hdy]
                  simp only [hdy, hy', ite_true]
                  dsimp [FT]
                  apply sumMapsGen_congr hn; intro p hp
                  simp [hdead'_none_T y hy' p hp]
                · have hdyf : dead y = false := by cases hc : dead y <;> simp_all
                  simp only [hdyf, Bool.false_eq_true, ite_false]
                  by_cases hy' : dead' y = true
                  · simp only [hy', ite_true]
                    have hro : rootOf q y = cur := by
                      dsimp [dead'] at hy'; simp only [hdyf, Bool.false_or, decide_eq_true_eq] at hy'; exact hy'
                    by_cases hyc : y = cur
                    · subst hyc; exact hcur_zero
                    · exact hcycle_zero y hdyf hro hyc
                  · have hyf' : dead' y = false := by cases hc : dead' y <;> simp_all
                    simp [hyf']
              rw [sumList_congr (finList n) _ _ hterms]
              have hpf := sumMapsGen_peel_filter hn allowed_T cur dead
                (fun p => if isRootedTree p then w (none :: (parkSeqAux p occ xs).1) else 0)
              rw [haT_cur] at hpf
              rw [hpf]
              dsimp [aT_fail, failAllowedT]
              rw [hro_opt]
          have hfail_eq : sumList (finList n) (fun y => if dead' y then FM y else 0) =
              n * sumList (finList n) (fun y => if dead' y then FT y else 0) := by
            rw [hfail_M, hfail_T]
            exact ih_xs occ q_fail dead' aM_fail aT_fail ro_fail hvs_fail (fun rest => w (none :: rest))
          have hlive_eq : sumList (finList n) (fun y => if !dead' y then FM y else 0) =
              n * sumList (finList n) (fun y => if !dead' y then FT y else 0) := by
            rw [← sumList_mul_left]
            apply sumList_congr; intro y _
            by_cases hy : (!dead' y) = true
            · simp only [hy, ite_true]
              have hyf' : dead' y = false := by cases hc : dead' y <;> simp_all
              have hdy : dead y = false := by
                cases hc : dead y with
                | false => rfl
                | true =>
                  exfalso
                  have ht' : dead' y = true := by dsimp [dead']; simp [hc]
                  rw [ht'] at hyf'; contradiction
              have hro_ne : rootOf q y ≠ cur := by
                intro h
                have ht' : dead' y = true := by dsimp [dead']; simp [h]
                rw [ht'] at hyf'; contradiction
              let q' := updateFun q cur (some y)
              let aM' := updateFun allowed_M cur [y]
              let aT' := updateFun allowed_T cur [y]
              have hvs' := validDualState_live hvs hocc_t hd_cur hq_cur hdy hro_ne
              change ValidDualState n occ q' dead aM' aT' root_opt at hvs'
              have hagree_x : ∀ t ≤ disp, iterate (qStep q') t x = iterate (qStep q) t x := by
                intro t ht
                induction t with
                | zero => rfl
                | succ t iht =>
                  rw [iterate_succ, iterate_succ, iht (by omega)]
                  obtain ⟨d, hd, _⟩ := hpath.2 t (by omega)
                  have hne_cur : iterate (qStep q) t x ≠ cur := fun h => by
                    rw [h, hq_cur] at hd; contradiction
                  dsimp [qStep, q']
                  rw [updateFun_ne q _ hne_cur]
              have hpath' : iterate (qStep q') (disp + 1) x = y ∧
                  ∀ t < disp + 1, ∃ d, q' (iterate (qStep q') t x) = some d ∧ occ (iterate (qStep q') t x) = true := by
                refine ⟨?_, fun t ht => ?_⟩
                · rw [iterate_succ, hagree_x disp (Nat.le_refl disp), hpath.1]; simp [qStep, q']
                · by_cases htd : t < disp
                  · obtain ⟨d, hd, ho⟩ := hpath.2 t htd
                    rw [hagree_x t (by omega)]
                    have hne_cur : iterate (qStep q) t x ≠ cur := fun h => by
                      rw [h, hq_cur] at hd; contradiction
                    exact ⟨d, by simp [q', hne_cur, hd], ho⟩
                  · have hte : t = disp := by omega
                    rw [hte, hagree_x disp (Nat.le_refl disp), hpath.1]
                    exact ⟨y, by simp [q'], hocc_t⟩
              have hlhs_y : FM y = sumMapsGen n n hn aM' (fun f =>
                  let res := walkStep f occ y fuel' (disp + 1)
                  let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                  w (res :: (parkSeqAux f occ' xs).1)) := by
                dsimp [FM]
                apply sumMapsGen_congr hn; intro f hf
                have hfc : f cur = y := by have hmem := hf cur; simp at hmem; exact hmem
                simp only [walkStep, hocc_t, ite_true, hfc]
              have hrhs_y : FT y = sumMapsGen n n hn aT' (fun p =>
                  if isRootedTree p then
                    let res := walkStep p occ y fuel' (disp + 1)
                    let occ' := match res with | some (v, _) => updateBool occ v true | none => occ
                    w (res :: (parkSeqAux p occ' xs).1)
                  else 0) := by
                dsimp [FT]
                apply sumMapsGen_congr hn; intro p hp
                have hpc : p cur = y := by have hmem := hp cur; simp at hmem; exact hmem
                simp only [walkStep, hocc_t, ite_true, hpc]
              rw [hlhs_y, hrhs_y]
              exact ih (disp + 1) (by omega) q' aM' aT' hvs' y hpath'
            · have hyf : (!dead' y) = false := by cases hc : !dead' y <;> simp_all
              simp [hyf]
          rw [hpeel_M, hpeel_T, Nat.mul_add, hfail_eq, hlive_eq]

theorem parkSeq_dual {n : Nat} (hn : 0 < n) (s : List (Fin n)) :
    ∀ (occ : Fin n → Bool) (q : Fin n → Option (Fin n)) (dead : Fin n → Bool)
      (allowed_M allowed_T : Fin n → List (Fin n)) (root_opt : Option (Fin n)),
      ValidDualState n occ q dead allowed_M allowed_T root_opt →
      ∀ (w : List (Option (Fin n × Nat)) → Nat),
      sumMapsGen n n hn allowed_M (fun f => w (parkSeqAux f occ s).1) =
        n * sumMapsGen n n hn allowed_T (fun p => if isRootedTree p then w (parkSeqAux p occ s).1 else 0) := by
  induction s with
  | nil =>
    intro occ q dead allowed_M allowed_T root_opt hvs w
    simp only [parkSeqAux]
    have hlhs : sumMapsGen n n hn allowed_M (fun _ => w []) =
        w [] * sumMapsGen n n hn allowed_M (fun _ => 1) := by
      rw [← sumMapsGen_mul_left]
      apply sumMapsGen_congr hn; intro _ _; simp
    have hrhs : sumMapsGen n n hn allowed_T (fun p => if isRootedTree p = true then w [] else 0) =
        w [] * sumMapsGen n n hn allowed_T (fun p => if isRootedTree p = true then 1 else 0) := by
      rw [← sumMapsGen_mul_left]
      apply sumMapsGen_congr hn; intro p _
      cases isRootedTree p <;> simp
    rw [hlhs, hrhs, dual_base_empty hn occ q dead allowed_M allowed_T root_opt hvs]
    ac_rfl
  | cons x xs ih =>
    intro occ q dead allowed_M allowed_T root_opt hvs w
    have hwalk := walk_dual_step hn xs ih n 0 (Nat.zero_add n) occ q dead allowed_M allowed_T root_opt hvs x x
      ⟨rfl, fun t ht => by omega⟩ w
    exact hwalk

-- Block 4D: Main Theorems & Axiom Verification

def finFunToList {m n : Nat} (s : Fin m → Fin n) : List (Fin n) :=
  (finList m).map s

def countMappingsWithTraj (n : Nat) (hn : 0 < n) (s : List (Fin n))
    (O : List (Option (Fin n × Nat))) : Nat :=
  sumMapsGen n n hn (fun _ => finList n) (fun f => if traj f s = O then 1 else 0)

def countTreesWithTraj (n : Nat) (hn : 0 < n) (s : List (Fin n))
    (O : List (Option (Fin n × Nat))) : Nat :=
  sumMapsGen n n hn (fun _ => finList n) (fun p => if isRootedTree p && decide (traj p s = O) then 1 else 0)

def F_nmk (n m k : Nat) (hn : 0 < n) : Nat :=
  sumMapsGen m n hn (fun _ => finList n) (fun s =>
    sumMapsGen n n hn (fun _ => finList n) (fun p =>
      if isRootedTree p && decide (defect p (finFunToList s) = k) then 1 else 0))

def M_nmk (n m k : Nat) (hn : 0 < n) : Nat :=
  sumMapsGen m n hn (fun _ => finList n) (fun s =>
    sumMapsGen n n hn (fun _ => finList n) (fun f =>
      if defect f (finFunToList s) = k then 1 else 0))

def D_F_nmk (n m k : Nat) (hn : 0 < n) : Nat :=
  sumMapsGen m n hn (fun _ => finList n) (fun s =>
    sumMapsGen n n hn (fun _ => finList n) (fun p =>
      if isRootedTree p && decide (defect p (finFunToList s) = k) then
        totalDisp p (finFunToList s)
      else 0))

def D_M_nmk (n m k : Nat) (hn : 0 < n) : Nat :=
  sumMapsGen m n hn (fun _ => finList n) (fun s =>
    sumMapsGen n n hn (fun _ => finList n) (fun f =>
      if defect f (finFunToList s) = k then totalDisp f (finFunToList s) else 0))

theorem countMappingsWithTraj_eq_n_mul_trees (n : Nat) (hn : 0 < n)
    (s : List (Fin n)) (O : List (Option (Fin n × Nat))) :
    countMappingsWithTraj n hn s O = n * countTreesWithTraj n hn s O := by
  unfold countMappingsWithTraj countTreesWithTraj traj parkSeq
  have hmain := parkSeq_dual hn s (fun _ => false) (fun _ => none) (fun _ => false)
    (fun _ => finList n) (fun _ => finList n) none validDualState_init
    (fun tr => if tr = O then 1 else 0)
  rw [hmain]
  congr 1
  apply sumMapsGen_congr hn; intro p _
  by_cases htp : isRootedTree p = true
  · simp [htp]
  · have htpf : isRootedTree p = false := by cases hc : isRootedTree p <;> simp_all
    simp [htpf]

theorem M_nmk_eq_n_mul_F_nmk (n m k : Nat) (hn : 0 < n) :
    M_nmk n m k hn = n * F_nmk n m k hn := by
  unfold M_nmk F_nmk
  rw [← sumMapsGen_mul_left]
  apply sumMapsGen_congr hn; intro s _
  unfold defect traj parkSeq
  have hmain := parkSeq_dual hn (finFunToList s) (fun _ => false) (fun _ => none) (fun _ => false)
    (fun _ => finList n) (fun _ => finList n) none validDualState_init
    (fun tr => if countNone tr = k then 1 else 0)
  rw [hmain]
  congr 1
  apply sumMapsGen_congr hn; intro p _
  by_cases htp : isRootedTree p = true
  · simp [htp]
  · have htpf : isRootedTree p = false := by cases hc : isRootedTree p <;> simp_all
    simp [htpf]

theorem D_M_nmk_eq_n_mul_D_F_nmk (n m k : Nat) (hn : 0 < n) :
    D_M_nmk n m k hn = n * D_F_nmk n m k hn := by
  unfold D_M_nmk D_F_nmk
  rw [← sumMapsGen_mul_left]
  apply sumMapsGen_congr hn; intro s _
  unfold defect totalDisp traj parkSeq
  have hmain := parkSeq_dual hn (finFunToList s) (fun _ => false) (fun _ => none) (fun _ => false)
    (fun _ => finList n) (fun _ => finList n) none validDualState_init
    (fun tr => if countNone tr = k then sumDisp tr else 0)
  rw [hmain]
  congr 1
  apply sumMapsGen_congr hn; intro p _
  by_cases htp : isRootedTree p = true
  · simp [htp]
  · have htpf : isRootedTree p = false := by cases hc : isRootedTree p <;> simp_all
    simp [htpf]

end DefectiveTreeParking

#print axioms DefectiveTreeParking.parkOcc_comm
#print axioms DefectiveTreeParking.finalOcc_perm
#print axioms DefectiveTreeParking.defect_perm
#print axioms DefectiveTreeParking.moon_weighted_tree_sum
#print axioms DefectiveTreeParking.treeExtCount_root
#print axioms DefectiveTreeParking.countMappingsWithTraj_eq_n_mul_trees
#print axioms DefectiveTreeParking.M_nmk_eq_n_mul_F_nmk
#print axioms DefectiveTreeParking.D_M_nmk_eq_n_mul_D_F_nmk
