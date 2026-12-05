import Proofs.BlsFp12CyclotomicPow.X86Segment

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte ScalarLeaf linear linear_pc)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (scalarShape execute_live_before)

def decodedTable := Crypto.Keccak256.decodeSequence
  decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions

def scalarCheckFrom : List (Nat × Instr) → Nat → List Instr → Bool
  | _, _, [] => true
  | [], _, _ :: _ => false
  | pair :: table, off, i :: rest =>
      decide (pair = (off, i)) && (scalarShape i.op).isSome &&
      (rest.isEmpty || linear i) && scalarCheckFrom table (off + i.len) rest

def scalarCheck (off : Nat) (ops : List Instr) : Bool :=
  match decodedTable with
  | none => false
  | some table => scalarCheckFrom (table.dropWhile fun p => p.1 < off) off ops

private theorem decode_order (limit offset : Nat) (chunks : List (Array UInt8))
    (table : List (Nat × Instr))
    (dec : Crypto.Keccak256.decodeSequence decodeChunk Instr.len limit offset chunks = some table) :
    (∀ p ∈ table, offset ≤ p.1) ∧ table.Pairwise (fun a b => a.1 < b.1) := by
  induction chunks generalizing offset table with
  | nil =>
    simp only [Crypto.Keccak256.decodeSequence] at dec
    split at dec <;> simp_all
  | cons first chunks ih =>
    cases read : decodeChunk first with
    | none => simp [Crypto.Keccak256.decodeSequence, read] at dec
    | some op =>
      by_cases width : 0 < op.len ∧ op.len = first.size
      · have progress : 0 < first.size := width.2 ▸ width.1
        cases tailAt : Crypto.Keccak256.decodeSequence decodeChunk Instr.len limit (offset + first.size) chunks with
        | none => simp [Crypto.Keccak256.decodeSequence, read, width.2, progress, tailAt] at dec
        | some tail =>
          have which : (offset, op) :: tail = table := by
            simpa [Crypto.Keccak256.decodeSequence, read, width.2, progress, tailAt, guard] using dec
          subst table
          obtain ⟨above, sorted⟩ := ih _ _ tailAt
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
          · intro p hit
            rcases List.mem_cons.mp hit with rfl | h
            · exact Nat.le_refl _
            · have base := above p h
              omega
          · intro p h
            have base := above p h
            omega
      · simp [Crypto.Keccak256.decodeSequence, read, width, guard] at dec

private theorem key_unique {sites : List (Nat × Instr)}
    (sorted : sites.Pairwise (fun a b => a.1 < b.1)) :
    ∀ p ∈ sites, ∀ q ∈ sites, p.1 = q.1 → p = q := by
  induction sites with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨first, restSorted⟩ := List.pairwise_cons.mp sorted
    intro p hp q hq same
    rcases List.mem_cons.mp hp with atHead | inTail
    · rcases List.mem_cons.mp hq with qHead | qTail
      · exact atHead.trans qHead.symm
      · have lt := first q qTail
        rw [atHead] at same
        omega
    · rcases List.mem_cons.mp hq with qHead | qTail
      · have lt := first p inTail
        rw [qHead] at same
        omega
      · exact ih restSorted p inTail q qTail same

private theorem decode_member {sites : List (Nat × Instr)} {off : Nat} {op : Instr}
    (tableAt : decodedTable = some sites) (atSite : (off, op) ∈ sites) : decodeAt off = some op := by
  have distinct := key_unique (decode_order _ _ _ _ tableAt).2
  change Crypto.Keccak256.instructionAt decodedTable off = _
  rw [tableAt]
  unfold Crypto.Keccak256.instructionAt
  have found : (sites.find? fun p => p.1 == off).isSome := List.find?_isSome.mpr
    ⟨(off, op), atSite, by simp⟩
  cases lookup : sites.find? (fun p => p.1 == off) with
  | none => simp [lookup] at found
  | some item =>
    have present := List.mem_of_find?_eq_some lookup
    have offEq : item.1 = off := by simpa using List.find?_some lookup
    have exactItem := distinct item present (off, op) atSite offEq
    simp [lookup, exactItem]

private theorem extent {off : Nat} {i : Instr} (found : decodeAt off = some i) :
    off + i.len ≤ byteLength x86Instructions := by
  change Crypto.Keccak256.instructionAt decodedTable off = some i at found
  unfold Crypto.Keccak256.instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨item, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have atSite : item = (off, i) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [atSite] at present
  obtain ⟨site⟩ := Crypto.Keccak256.decodedBytes scanned present
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

private theorem image_in_address_space : byteLength x86Instructions < 2^64 := by decide +kernel

def Grants (a : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
      (∃ accesses : List DataAccess, observed s i = some accesses ∧
        ∀ access ∈ accesses, ∀ p, DataByte access p → canonical p = true ∧
          if access.write then a.writable p else a.readable p) ∧
      Grants a rest (step i s)

private theorem drop_subset {α : Type} (pred : α → Bool) (items : List α) :
    ∀ p ∈ items.dropWhile pred, p ∈ items := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    intro p seen
    by_cases h : pred head = true
    · simp [List.dropWhile, h] at seen
      exact List.mem_cons_of_mem _ (ih p seen)
    · simpa [List.dropWhile, h] using seen

theorem scalar_ready {start s : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (checked : scalarCheck off ops = true) (pc : s.rip = start.rip + BitVec.ofNat 64 off)
    (granted : Grants a ops s) (finished : (execute ops s).ms = none) :
    Ready start a s ops := by
  unfold scalarCheck at checked
  cases tableAt : decodedTable with
  | none => simp [tableAt] at checked
  | some table =>
    simp only [tableAt] at checked
    generalize kept : table.dropWhile (fun p => p.1 < off) = cursor at checked
    have included : ∀ x ∈ cursor, x ∈ table := by
      rw [← kept]
      exact drop_subset _ table
    clear kept
    induction ops generalizing s off cursor with
    | nil => exact .nil _
    | cons i rest ih =>
      cases cursor with
      | nil => simp [scalarCheckFrom] at checked
      | cons here cursor =>
        simp only [scalarCheckFrom, Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨rfl, valid⟩, straight⟩, later⟩ := checked
        obtain ⟨⟨data, seen, allowed⟩, remainder⟩ := granted
        have exactDecode := decode_member tableAt (included _ List.mem_cons_self)
        have scalar : ScalarLeaf i := by
          obtain ⟨⟨kind, form⟩, _⟩ := Option.isSome_iff_exists.mp valid
          exact ⟨kind, form⟩
        have live := execute_live_before (i :: rest) s finished
        have bound := extent exactDecode
        have fits := image_in_address_space
        refine .cons off live pc (by omega) bound exactDecode (.scalar scalar) seen allowed ?_
        cases rest with
        | nil => exact .nil _
        | cons j js =>
          have next := execute_live_before (j :: js) (step i s) finished
          have advances := linear_pc scalar live next (by simpa using straight)
          rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at advances
          exact ih advances remainder finished cursor later (fun x h => included x (List.mem_cons_of_mem _ h))

theorem scalar_replay {start s : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (checked : scalarCheck off ops = true) (pc : s.rip = start.rip + BitVec.ofNat 64 off)
    (granted : Grants a ops s) (finished : (execute ops s).ms = none)
    (placed : Placed start s a) :
    ∃ events, LinkedReplay (wrapperFamily start.rip) a s events (execute ops s) ∧
      events.length = ops.length :=
  replay (scalar_ready checked pc granted finished) placed

theorem scalar_observations {start s : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (checked : scalarCheck off ops = true) (pc : s.rip = start.rip + BitVec.ofNat 64 off)
    (granted : Grants a ops s) (finished : (execute ops s).ms = none)
    (placed : Placed start s a) :
    LinkedReplay (wrapperFamily start.rip) a s (observations ops s) (execute ops s) :=
  replay_exact (scalar_ready checked pc granted finished) placed

theorem scalarFragments :
    scalarCheck 0 capture = true ∧ scalarCheck 0x63c squareArgs = true ∧
    scalarCheck 0x654 multiplyArgs = true ∧ scalarCheck 0x647 testArgs = true ∧
    scalarCheck 0x22c release = true ∧ scalarCheck 0x669 release = true := by
  decide +kernel

end Crypto.BlsFp12CyclotomicPow.X86_64
