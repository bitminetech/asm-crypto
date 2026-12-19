import Proofs.BlsPairingCheck.X86Path
import Proofs.BlsMillerLoop.X86Replay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte ScalarLeaf linear linear_pc)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (scalarShape execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp12CyclotomicPow.X86_64 (WrapperForm observed observations Grants)

variable [FeatureProfile]

def decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk (bytes hasADX)

structure Placed (start now : Cpu) (a : Authority) : Prop where
  image : ∀ i : Piece, loaded (i.bytes start) (i.addr start) now
  execute : ∀ i : Piece, CodeAuthority (i.bytes start) (i.addr start) a

theorem step_at {start curr : Cpu} {a : Authority} {offset : Nat} {i : Instr} {data : List DataAccess}
    (placed : Placed start curr a) (live : curr.ms = none)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (bound : offset + i.len ≤ byteLength (bytes hasADX)) (decoded : decodeAt offset = some i)
    (form : WrapperForm i) (seen : observed curr i = some data)
    (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
      if access.write then a.writable p else a.readable p) :
    LinkedReplay (wrapper start.rip) a curr [(curr.rip, i, data)] (X86.step i curr) := by
  have parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (bytes hasADX) offset = some i := by
    exact decoded
  have fetched : Crypto.X86_64.FieldReplay.fetch decodeChunk (bytes hasADX) start.rip curr = some i := fetch_loaded (placed.image .wrapper) pc fits parsed
  have permitted : PermittedAccesses a curr i data := by
    refine ⟨?_, grants⟩
    intro p hit
    obtain ⟨j, inside, atAddress⟩ := hit
    change j < i.len at inside
    have inImage : offset + j < byteLength (bytes hasADX) := by omega
    have auth : canonical (start.rip + BitVec.ofNat 64 (offset+j)) = true ∧ a.executable (start.rip + BitVec.ofNat 64 (offset+j)) := (placed.execute .wrapper).code (offset + j) inImage
    change p = curr.rip + BitVec.ofNat 64 j at atAddress
    rw [atAddress, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact auth
  exact .step (r := ()) live fetched form seen permitted (.nil _)

theorem register_at {start curr : Cpu} {a : Authority} {offset : Nat} {i : Instr} {data : List DataAccess}
    (placed : Placed start curr a) (live : curr.ms = none)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (bound : offset + i.len ≤ byteLength (bytes hasADX)) (decoded : decodeAt offset = some i)
    (form : RegisterForm i) (seen : some [] = some data)
    (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
      if access.write then a.writable p else a.readable p) :
    LinkedReplay (registerFamily start.rip) a curr [(curr.rip, i, data)] (X86.step i curr) := by
  have parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (bytes hasADX) offset = some i := by
    exact decoded
  have fetched : Crypto.X86_64.FieldReplay.fetch decodeChunk (bytes hasADX) start.rip curr = some i := fetch_loaded (placed.image .wrapper) pc fits parsed
  have permitted : PermittedAccesses a curr i data := by
    refine ⟨?_, grants⟩
    intro p hit
    obtain ⟨j, inside, atAddress⟩ := hit
    change j < i.len at inside
    have inImage : offset + j < byteLength (bytes hasADX) := by omega
    have auth : canonical (start.rip + BitVec.ofNat 64 (offset+j)) = true ∧ a.executable (start.rip + BitVec.ofNat 64 (offset+j)) := (placed.execute .wrapper).code (offset + j) inImage
    change p = curr.rip + BitVec.ofNat 64 j at atAddress
    rw [atAddress, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact auth
  exact .step (r := ()) live fetched form seen permitted (.nil _)

theorem LinkedReplay.placed {start curr out : Cpu} {a : Authority} {events : List Event}
    (run : LinkedReplay (wrapper start.rip) a curr events out)
    (before : Placed start curr a) : Placed start out a :=
  ⟨fun image => run.keeps_code (before.execute image) (before.image image), before.execute⟩

/-- Inputs to replaying a native fragment. The current address is checked even
for control transfers. Grants and observation lists come from the current CPU. -/
inductive Ready (start : Cpu) (a : Authority) : Cpu → List Instr → Prop where
  | nil (s : Cpu) : Ready start a s []
  | cons {s : Cpu} {i : Instr} {tail : List Instr} {data : List DataAccess} (offset : Nat)
      (live : s.ms = none) (pc : s.rip = start.rip + BitVec.ofNat 64 offset)
      (fits : offset < 2 ^ 64) (image : offset + i.len ≤ byteLength (bytes hasADX))
      (bound : decodeAt offset = some i) (shape : WrapperForm i)
      (seen : observed s i = some data)
      (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
        if access.write then a.writable p else a.readable p)
      (after : Ready start a (X86.step i s) tail) : Ready start a s (i :: tail)

theorem replay_exact {start curr : Cpu} {a : Authority} {ops : List Instr}
    (ready : Ready start a curr ops) (placed : Placed start curr a) :
    LinkedReplay (wrapper start.rip) a curr (observations ops curr) (execute ops curr) := by
  induction ready with
  | nil => exact .nil _
  | cons off live pc fits bound decoded form seen grants _ ih =>
    have one := step_at placed live pc fits bound decoded form seen grants
    have later := ih (LinkedReplay.placed one placed)
    simp only [observations, seen, Option.getD_some]
    exact one.append later

def decodedTable := Crypto.Keccak256.decodeSequence
  decodeChunk Instr.len (byteLength (bytes hasADX)) 0 (bytes hasADX)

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

omit [FeatureProfile] in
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

omit [FeatureProfile] in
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
    off + i.len ≤ byteLength (bytes hasADX) := by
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

private theorem image_in_address_space : byteLength (bytes hasADX) < 2^64 := by
  cases ‹FeatureProfile› with | mk adx => cases adx <;> decide +kernel

omit [FeatureProfile] in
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
          have next := execute_live_before (j :: js) (X86.step i s) finished
          have advances := linear_pc scalar live next (by simpa using straight)
          rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at advances
          exact ih advances remainder finished cursor later (fun x h => included x (List.mem_cons_of_mem _ h))

theorem scalar_observations {start s : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (checked : scalarCheck off ops = true) (pc : s.rip = start.rip + BitVec.ofNat 64 off)
    (granted : Grants a ops s) (finished : (execute ops s).ms = none)
    (placed : Placed start s a) :
    LinkedReplay (wrapper start.rip) a s (observations ops s) (execute ops s) :=
  replay_exact (scalar_ready checked pc granted finished) placed

#print axioms step_at
#print axioms register_at
#print axioms LinkedReplay.placed
#print axioms replay_exact
#print axioms scalar_ready
#print axioms scalar_observations

end Crypto.BlsPairingCheck.X86_64
