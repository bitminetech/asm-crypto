import Proofs.BlsFp12MulLine.Memory

namespace Crypto.BlsFp12MulLine

open Crypto.BlsFp6Neg (fp2Region fullRegion readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFp6Mul (fromFp toFp2 fromFp2 toFp6 fromFp6 fromFp_toFp)
open Crypto.BlsFp12Mul (recovered_value validated_output decoded_values element values toFp12 fromFp12)
open Crypto.X25519.Add (Word)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (Fp2 Fp6 Fp12)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem validated_fp2 (r : BlsFp2Add.Coefficients) (value : Fp2)
    (sound : r.values = fromFp2 value) : r.canonical := by
  have lo := congrArg Prod.fst sound
  have hi := congrArg Prod.snd sound
  change r.c0.value = fromFp value.c0 at lo
  change r.c1.value = fromFp value.c1 at hi
  change r.c0.value < BlsFpNeg.modulus ∧ r.c1.value < BlsFpNeg.modulus
  rw [lo, hi]
  exact ⟨value.c0.lt, value.c1.lt⟩

theorem decoded_fp2 (r : BlsFp2Add.Coefficients) (canonical : r.canonical) :
    fromFp2 (toFp2 (BlsFp6MulV.representative r.bytes)) = r.values := by
  unfold fromFp2 toFp2 BlsFp6MulV.representative
  simp only [BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words,
    fromFp_toFp, Nat.mod_eq_of_lt canonical.1, Nat.mod_eq_of_lt canonical.2]

theorem recovered_fp2 (r : BlsFp2Add.Coefficients) (value : Fp2)
    (sound : r.values = fromFp2 value) : toFp2 (BlsFp6MulV.representative r.bytes) = value :=
  fp2_injective ((decoded_fp2 r (validated_fp2 r value sound)).trans sound)

def Site.outputRegion (l : Layout) : Site → Region
  | .fp2 d _ => fp2Region (d.address l)
  | .fp6 d _ => fullRegion (d.address l)

def Site.Sound (l : Layout) (m n : Arm64.Memory) : Site → Prop
  | .fp2 d op => ∃ value, op.eval (slots l m) = some value ∧
      (readFp2 n (d.address l)).values = fromFp2 value
  | .fp6 d op => ∃ value, op.eval (slots l m) = some value ∧
      (readFp6 n (d.address l)).values = fromFp6 value

structure Step (l : Layout) (site : Site) (m n : Arm64.Memory) : Prop where
  sound : site.Sound l m n
  frame : ∀ p, ¬ l.child.Contains p → ¬ (site.outputRegion l).Contains p → n.cells p = m.cells p

inductive Flow (l : Layout) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m) : Flow l [] m m
  | cons {site tail m mid out} (first : Step l site m mid) (rest : Flow l tail mid out) :
    Flow l (site :: tail) m out

private theorem Values.read_store (s : Values) (value : Fp2) (d : Destination) (a : Operand) :
    (s.store value d).read a = if a = .writable d then some value else s.read a := by
  cases a with
  | line i => cases d <;> rfl
  | writable src =>
    cases d <;> cases src <;>
      simp (config := {decide := true}) [Values.store, Values.read]
    split <;> rfl

private theorem Values.read_injective : Function.Injective Values.read := by
  intro s t same
  cases s
  cases t
  simp only [Values.mk.injEq]
  refine ⟨funext (fun i => ?_), funext (fun i => ?_), funext (fun i => ?_)⟩
  · exact Option.some.inj (congrFun same (.writable (.accumulator i)))
  · exact Option.some.inj (congrFun same (.line i))
  · exact congrFun same (temporary i)

private theorem same_pair {l : Layout} {site : Site} {m n : Arm64.Memory} (fit : l.Valid)
    (h : Step l site m n) (a : Operand)
    (away : (fp2Region (a.address l)).Disjoint (site.outputRegion l)) :
    readFp2 n (a.address l) = readFp2 m (a.address l) :=
  fp2_bytes_agree n m (a.valid fit) (fun p held => h.frame p
    (fun child => a.child_apart fit p ⟨child, held⟩) (fun output => away p ⟨held, output⟩))

private theorem same_operand {l : Layout} {site : Site} {m n : Arm64.Memory} (fit : l.Valid)
    (h : Step l site m n) (a : Operand)
    (away : (fp2Region (a.address l)).Disjoint (site.outputRegion l)) :
    read2 l n a = read2 l m a := by
  unfold read2
  rw [same_pair fit h a away]

private theorem Step.store2 {l : Layout} {m n : Arm64.Memory} {d : Destination} {op : Op2}
    (fit : l.Valid) (h : Step l (.fp2 d op) m n) (value : Fp2)
    (written : (readFp2 n (d.address l)).values = fromFp2 value) :
    slots l n = (slots l m).store value d := by
  apply Values.read_injective
  funext a
  rw [Values.read_store, slots_read, slots_read]
  by_cases eq : a = .writable d
  · subst a
    rw [if_pos rfl]
    exact congrArg some (recovered_fp2 _ value written)
  · rw [if_neg eq, same_operand fit h a (a.disjoint fit (.writable d) eq)]

private def component (v : Fp6) : Fin 3 → Fp2
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2

private theorem Values.read_store6 (s : Values) (v : Fp6) (d : Fp6Slot) (a : Operand) :
    (s.store6 v d).read a =
      if a = d.operand 2 then some v.c2
      else if a = d.operand 1 then some v.c1
      else if a = d.operand 0 then some v.c0
      else s.read a := by
  simp only [Values.store6, Values.read_store]
  rfl

private theorem Values.read_store6_hit (s : Values) (v : Fp6) (d : Fp6Slot) (i : Fin 3) :
    (s.store6 v d).read (d.operand i) = some (component v i) := by
  have separated (a b : Fin 3) (different : a ≠ b) : d.operand a ≠ d.operand b := by
    intro clash
    exact different (d.coefficient_injective (Operand.writable.inj clash))
  rw [Values.read_store6]
  fin_cases i
  · have a := separated 0 2 (by decide)
    have b := separated 0 1 (by decide)
    change (if d.operand 0 = d.operand 2 then _ else if d.operand 0 = d.operand 1 then _
      else if d.operand 0 = d.operand 0 then _ else _) = some v.c0
    rw [if_neg a, if_neg b, if_pos rfl]
  · have a := separated 1 2 (by decide)
    change (if d.operand 1 = d.operand 2 then _ else if d.operand 1 = d.operand 1 then _
      else if d.operand 1 = d.operand 0 then _ else _) = some v.c1
    rw [if_neg a, if_pos rfl]
  · change (if d.operand 2 = d.operand 2 then _ else _) = some v.c2
    rw [if_pos rfl]

private theorem Values.read_store6_miss (s : Values) (v : Fp6) (d : Fp6Slot) (a : Operand)
    (away : ∀ i, a ≠ d.operand i) : (s.store6 v d).read a = s.read a := by
  rw [Values.read_store6, if_neg (away 2), if_neg (away 1), if_neg (away 0)]

private theorem Step.store6 {l : Layout} {m n : Arm64.Memory} {d : Fp6Slot} {op : Op6}
    (fit : l.Valid) (h : Step l (.fp6 d op) m n) (value : Fp6)
    (written : (readFp6 n (d.address l)).values = fromFp6 value) :
    slots l n = (slots l m).store6 value d := by
  apply Values.read_injective
  funext a
  by_cases touches : ∃ i, a = d.operand i
  · obtain ⟨i, rfl⟩ := touches
    rw [Values.read_store6_hit, slots_read]
    have stored : read6 l n d = value := recovered_value _ (validated_output _ _ written) _ written
    rw [read6_coefficients] at stored
    have matched := congrArg (fun q => component q i) stored
    fin_cases i <;> exact congrArg some matched
  · have apart (i : Fin 3) : a ≠ d.operand i := fun eq => touches ⟨i, eq⟩
    rw [Values.read_store6_miss _ _ _ _ apart, slots_read, slots_read]
    apply congrArg some
    apply same_operand fit h a
    intro p ⟨inA, inOut⟩
    obtain ⟨i, inDest⟩ := d.exhaustive fit inOut
    exact a.disjoint fit (d.operand i) (apart i) p ⟨inA, inDest⟩

theorem Step.simulate {l : Layout} {m n : Arm64.Memory} {site : Site} (fit : l.Valid)
    (h : Step l site m n) : site.apply (slots l m) = some (slots l n) := by
  cases site with
  | fp2 d op =>
    obtain ⟨v, result, written⟩ := h.sound
    rw [Site.apply, result, Step.store2 fit h v written]
    rfl
  | fp6 d op =>
    obtain ⟨v, result, written⟩ := h.sound
    rw [Site.apply, result, Step.store6 fit h v written]
    rfl

theorem Flow.simulate {l : Layout} {m n : Arm64.Memory} {sites : List Site} (fit : l.Valid)
    (h : Flow l sites m n) : sites.foldlM Site.apply (slots l m) = some (slots l n) := by
  induction h with
  | nil => rfl
  | cons first rest ih => simpa [List.foldlM, first.simulate fit] using ih

def Site.writes : Site → List Operand
  | .fp2 d _ => [.writable d]
  | .fp6 d _ => [d.operand 0, d.operand 1, d.operand 2]

def Site.reads : Site → List Operand
  | .fp2 _ (.multiply a b) | .fp2 _ (.add a b) | .fp2 _ (.subtract a b) => [a, b]
  | .fp2 _ (.twist a) => [a]
  | .fp6 _ (.add a b) | .fp6 _ (.subtract a b) =>
      [a.operand 0, a.operand 1, a.operand 2, b.operand 0, b.operand 1, b.operand 2]
  | .fp6 _ (.rotate a) => [a.operand 0, a.operand 1, a.operand 2]

def Operand.ready (written : List Operand) : Operand → Bool
  | .writable (.scratch i) => written.contains (temporary i)
  | _ => true

def checked (written : List Operand) : List Site → Bool
  | [] => true
  | site :: rest => site.reads.all (Operand.ready written) && checked (site.writes ++ written) rest

theorem checked_plan : checked [] plan = true := by decide +kernel

def Canonical (l : Layout) (m : Arm64.Memory) (written : List Operand) : Prop :=
  ∀ a : Operand, a.ready written = true → (readFp2 m (a.address l)).canonical

private theorem Fp6Slot.canonical_lane {l : Layout} {m : Arm64.Memory} {d : Fp6Slot}
    (h : (readFp6 m (d.address l)).canonical) (i : Fin 3) :
    (readFp2 m ((d.operand i).address l)).canonical := by
  rw [Fp6Slot.coefficient_address]
  rcases h with ⟨first, second, third⟩
  fin_cases i
  · exact first
  · exact second
  · exact third

theorem Step.canonical {l : Layout} {m n : Arm64.Memory} {site : Site} {written : List Operand}
    (fit : l.Valid) (h : Step l site m n) (before : Canonical l m written) :
    Canonical l n (site.writes ++ written) := by
  intro a ready
  by_cases hit : a ∈ site.writes
  · cases site with
    | fp2 d op =>
      have eq : a = .writable d := List.mem_singleton.mp hit
      subst a
      obtain ⟨result, _, value⟩ := h.sound
      exact validated_fp2 _ result value
    | fp6 d op =>
      have included : ∃ i, a = d.operand i := by
        simp only [Site.writes, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with x | x | x
        · exact ⟨0, x⟩
        · exact ⟨1, x⟩
        · exact ⟨2, x⟩
      obtain ⟨i, rfl⟩ := included
      obtain ⟨result, _, value⟩ := h.sound
      exact Fp6Slot.canonical_lane (validated_output _ result value) i
  · have old : a.ready written = true := by
      cases a with
      | line _ => rfl
      | writable target =>
        cases target with
        | accumulator _ => rfl
        | scratch i =>
          apply List.contains_iff_mem.mpr
          exact (List.mem_append.mp (List.contains_iff_mem.mp ready)).resolve_left hit
    rw [same_pair fit h a]
    · exact before a old
    · intro p ⟨inA, inOut⟩
      cases site with
      | fp2 d op =>
        refine a.disjoint fit (.writable d) ?_ p ⟨inA, inOut⟩
        intro same
        exact hit (List.mem_singleton.mpr same)
      | fp6 d op =>
        obtain ⟨i, inLane⟩ := d.exhaustive fit inOut
        refine a.disjoint fit (d.operand i) ?_ p ⟨inA, inLane⟩
        intro same
        apply hit
        rw [same]
        fin_cases i
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Flow.canonical {l : Layout} {m n : Arm64.Memory} {sites : List Site} {written : List Operand}
    (fit : l.Valid) (h : Flow l sites m n) (before : Canonical l m written) :
    ∃ final, Canonical l n final := by
  induction h generalizing written with
  | nil => exact ⟨written, before⟩
  | cons first _ ih => exact ih (first.canonical fit before)

private theorem slots_accumulator (l : Layout) (m : Arm64.Memory) (i : Fin 2) :
    read6 l m (.accumulator i) = if i = 0 then (slots l m).output.c0 else (slots l m).output.c1 := by
  rw [read6_coefficients]
  fin_cases i <;> rfl

theorem slots_value (l : Layout) (m : Arm64.Memory) :
    (slots l m).output = toFp12 (element m l.accumulator) := by
  have low := slots_accumulator l m 0
  have high := slots_accumulator l m 1
  change toFp6 (readFp6 m (l.accumulator + 0#64)).bytes = (slots l m).output.c0 at low
  change toFp6 (readFp6 m (l.accumulator + 288#64)).bytes = (slots l m).output.c1 at high
  rw [BitVec.add_zero] at low
  change (slots l m).output =
    ⟨toFp6 (readFp6 m l.accumulator).bytes, toFp6 (readFp6 m (l.accumulator + 288#64)).bytes⟩
  rw [low, high]

theorem slots_line (l : Layout) (m : Arm64.Memory) :
    (⟨⟨(slots l m).line 0, (slots l m).line 1, EthLib.Cryptography.Fp2.zero⟩,
      ⟨EthLib.Cryptography.Fp2.zero, (slots l m).line 2, EthLib.Cryptography.Fp2.zero⟩⟩ : Fp12) =
        toFp12Line (readLine l m) := by
  have eq : (Operand.line 0).address l = l.line := by
    change l.line + 0#64 = l.line
    exact BitVec.add_zero _
  simp only [toFp12Line, readLine, slots, read2, eq]
  rfl

private theorem canonical_state {l : Layout} {m : Arm64.Memory} {written : List Operand}
    (known : Canonical l m written) (i : Fin 2) :
    (readFp6 m ((Fp6Slot.accumulator i).address l)).canonical := by
  have can (j : Fin 3) : (readFp2 m (((Fp6Slot.accumulator i).operand j).address l)).canonical :=
    known _ rfl
  simp only [Fp6Slot.coefficient_address] at can
  exact ⟨can 0, can 1, can 2⟩

private theorem final_decode {l : Layout} {m : Arm64.Memory} {written : List Operand}
    (final : Canonical l m written) :
    fromFp12 (toFp12 (element m l.accumulator)) = values m l.accumulator := by
  have first := canonical_state final 0
  have second := canonical_state final 1
  change (readFp6 m (l.accumulator + 0#64)).canonical at first
  change (readFp6 m (l.accumulator + 288#64)).canonical at second
  rw [BitVec.add_zero] at first
  exact Prod.ext (decoded_values _ first) (decoded_values _ second)

attribute [local irreducible] plan

theorem Flow.value {l : Layout} {m n : Arm64.Memory} (fit : l.Valid) (h : Flow l plan m n)
    (initial : Canonical l m []) :
    values n l.accumulator = reference (element m l.accumulator) (readLine l m) := by
  obtain ⟨_, final⟩ := h.canonical fit initial
  have folded := congrArg (Option.map Values.output) (h.simulate fit)
  have observed := Option.some.inj (folded.symm.trans (plan_reference (slots l m)))
  rw [slots_value, slots_value, slots_line] at observed
  exact (final_decode final).symm.trans (congrArg fromFp12 observed)

end Crypto.BlsFp12MulLine
