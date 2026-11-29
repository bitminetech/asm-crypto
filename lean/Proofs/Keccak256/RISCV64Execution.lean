import Proofs.Keccak256.RISCV64RoundExecution
import Proofs.Keccak256.InstructionBytes
import Models.RISCV64SHA256Fetch
import Proofs.RISCV64.Execution

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

def Op.linear : Op → Bool
  | .core (.scalar i) => i.linear
  | .core (.jal ..) => false
  | _ => true

theorem Op.linear_pc {i : Op} (known : i.linear = true) (cpu : CPU) :
    (i.step cpu).pc = cpu.pc + BitVec.ofNat 64 i.width := by
  cases i with
  | xorImmediate => rfl
  | core core =>
    cases core with
    | sub | lui => rfl
    | jal => simp [linear] at known
    | scalar instruction => exact instruction.linear_pc known cpu

inductive AddressPath (base : Addr) : CPU → List Op → Prop where
  | nil (s : CPU) : AddressPath base s []
  | step {cpu : CPU} {offset : Nat} {op : Op} {tail : List Op}
      (pc : cpu.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
      (atCode : decodeAt offset = some op)
      (later : AddressPath base (op.step cpu) tail) :
      AddressPath base cpu (op :: tail)

theorem AddressPath.append {base : Addr} {cpu : CPU} {one two : List Op}
    (first : AddressPath base cpu one) (second : AddressPath base (runRoundCode one cpu) two) :
    AddressPath base cpu (one ++ two) := by
  induction first with
  | nil => exact second
  | step atPC fits decoded _ ih => exact .step atPC fits decoded (ih second)

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | offset, op :: rest => (decide (decodeAt offset = some op ∧ offset < 2^64) &&
      (rest.isEmpty || op.linear)) && checkFragment (offset + op.width) rest

set_option maxRecDepth 8192 in
theorem fragment_path {base : Addr} {cpu : CPU} {code : List Op} {offset : Nat}
    (verified : checkFragment offset code = true) (pc : cpu.pc = base + BitVec.ofNat 64 offset) :
    AddressPath base cpu code := by
  induction code generalizing offset cpu with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    have first := verified.1.1
    refine .step pc first.2 first.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons next tail =>
      have selected : op.linear = true := verified.1.2
      have address := op.linear_pc selected cpu
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at address
      exact ih verified.2 address

def loaded (base : Addr) (cpu : CPU) : Prop :=
  CodeLoaded (fun address => UInt8.ofBitVec (cpu.mem.read8 address)) base instructions

def Op.retiredReturn : Op → Bool
  | .core (.scalar ⟨.ret, _⟩) => true
  | _ => false

def Op.observations (instruction : Op) (cpu : CPU) : List Access :=
  match instruction with
  | .core (.scalar i) => i.observations cpu
  | op => [.fetch cpu.pc op.width]

def allowed (cpu : CPU) : Access → Bool := Access.permitted cpu.mem

/-- Determine the width from the checked instruction starts, then decode the
bytes fetched from the actual code mapping at the current PC. -/
def fetch (base : Addr) (cpu : CPU) : Option Op := do
  let offset := (cpu.pc - base).toNat
  let expected ← decodeAt offset
  decodeChunk (fetchBytes (fun address => UInt8.ofBitVec (cpu.mem.read8 address)) cpu.pc expected.width)

set_option maxRecDepth 8192 in
theorem fetch_loaded {base : Addr} {cpu : CPU} {offset : Nat} {instruction : Op}
    (load : loaded base cpu) (atEntry : cpu.pc = base + BitVec.ofNat 64 offset)
    (bound : offset < 2^64) (start : decodeAt offset = some instruction) :
    fetch base cpu = some instruction := by
  have rel : (cpu.pc - base).toNat = offset := by
    rw [atEntry, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  unfold fetch
  rw [rel]
  change (decodeAt offset).bind (fun expected =>
    decodeChunk (fetchBytes (fun address => UInt8.ofBitVec (cpu.mem.read8 address)) cpu.pc expected.width)) = _
  rw [start, Option.bind_some, atEntry]
  unfold decodeAt instructionAt at start
  obtain ⟨sites, decodedSites, picked⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨entry, found, result⟩ := Option.bind_eq_some_iff.mp picked
  have present := List.mem_of_find?_eq_some found
  have offsetAt : entry.1 = offset := by simpa using List.find?_some found
  have inst : entry.2 = instruction := Option.some.inj result
  have inCode : (offset, instruction) ∈ sites := by
    convert present using 1
    exact (Prod.ext offsetAt inst).symm
  obtain ⟨site⟩ := decodedBytes decodedSites inCode
  exact site.fetch_code load

/-- Retire a prefix while recording the actual fetch and data accesses. Each
guard, including the read and write permissions, is checked before the step. -/
inductive Execution (base : Addr) : CPU → List Op → List Access → CPU → Prop where
  | nil (cpu : CPU) : Execution base cpu [] [] cpu
  | step {cpu out : CPU} {instruction : Op} {instructions : List Op} {events : List Access}
      (fetched : fetch base cpu = some instruction)
      (grants : (instruction.observations cpu).all (allowed cpu) = true)
      (rest : Execution base (instruction.step cpu) instructions events out) :
    Execution base cpu (instruction :: instructions) (instruction.observations cpu ++ events) out

theorem Execution.append {base : Addr} {cpu middle out : CPU} {front back : List Op} {first last : List Access}
    (head : Execution base cpu front first middle) (tail : Execution base middle back last out) :
    Execution base cpu (front ++ back) (first ++ last) out := by
  induction head with
  | nil => exact tail
  | step fetched grants _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Execution.step fetched grants (ih tail)

/-- A phase proof supplies the actual retired addresses and permission
checks. The execution certificate fetches and decodes that path from memory. -/
inductive PhasePath (base : Addr) : CPU → List (Nat × Op) → Prop where
  | nil (cpu : CPU) : PhasePath base cpu []
  | step {cpu : CPU} {offset : Nat} {instruction : Op} {tail : List (Nat × Op)}
      (code : loaded base cpu) (address : cpu.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
      (decoded : decodeAt offset = some instruction)
      (permissions : (instruction.observations cpu).all (allowed cpu) = true)
      (rest : PhasePath base (instruction.step cpu) tail) :
      PhasePath base cpu ((offset, instruction) :: tail)

theorem PhasePath.execute {base : Addr} {cpu : CPU} {path : List (Nat × Op)}
    (entry : PhasePath base cpu path) :
    ∃ events, Execution base cpu (path.map Prod.snd) events (runRoundCode (path.map Prod.snd) cpu) := by
  induction entry with
  | nil cpu => exact ⟨[], .nil cpu⟩
  | step code address fits decoded permissions _ ih =>
    obtain ⟨events, execution⟩ := ih
    exact ⟨_, Execution.step (fetch_loaded code address fits decoded) permissions execution⟩

def runWithFetch (lookup : CPU → Option Op) : Nat → CPU → Option (CPU × List Access)
  | 0, _ => none
  | fuel + 1, cpu =>
    match lookup cpu with
    | none => none
    | some instruction =>
      let events := instruction.observations cpu
      let mid := instruction.step cpu
      if events.all (allowed cpu) then
        if instruction.retiredReturn then some (mid, events)
        else (runWithFetch lookup fuel mid).map fun (out, rest) => (out, events ++ rest)
      else none

def runToReturn (base : Addr) : Nat → CPU → Option (CPU × List Access) :=
  runWithFetch (fetch base)

private theorem runToReturn_end (lookup : CPU → Option Op) (fuel : Nat) (cpu : CPU) (instruction : Op)
    (fetched : lookup cpu = some instruction)
    (grants : (instruction.observations cpu).all (allowed cpu) = true)
    (returns : instruction.retiredReturn = true) :
    runWithFetch lookup (fuel + 1) cpu = some (instruction.step cpu, instruction.observations cpu) := by
  rw [runWithFetch, fetched]
  change (if (instruction.observations cpu).all (allowed cpu) then
    if instruction.retiredReturn then some (instruction.step cpu, instruction.observations cpu)
    else _ else none) = _
  rw [if_pos grants, if_pos returns]

private theorem runToReturn_more (lookup : CPU → Option Op) (fuel : Nat) (cpu : CPU) (instruction : Op)
    (fetched : lookup cpu = some instruction)
    (grants : (instruction.observations cpu).all (allowed cpu) = true)
    (continues : instruction.retiredReturn = false) (out : CPU) (rest : List Access)
    (ran : runWithFetch lookup fuel (instruction.step cpu) = some (out, rest)) :
    runWithFetch lookup (fuel + 1) cpu = some (out, instruction.observations cpu ++ rest) := by
  rw [runWithFetch, fetched]
  change (if (instruction.observations cpu).all (allowed cpu) then
    if instruction.retiredReturn then _ else (runWithFetch lookup fuel (instruction.step cpu)).map _
    else none) = _
  rw [if_pos grants, if_neg (by rw [continues]; decide), ran]
  rfl

private theorem nonReturn {flag : Bool} (h : (!flag) = true) : flag = false := by
  cases flag <;> cases h <;> rfl

attribute [local irreducible] fetch runWithFetch

theorem Execution.firstReturn {base : Addr} {cpu out : CPU} {code : List Op} {events : List Access}
    (execution : Execution base cpu code events out)
    (returned : code.getLast?.map Op.retiredReturn = some true)
    (body : code.dropLast.all (fun instruction => !instruction.retiredReturn) = true)
    {fuel : Nat} (room : code.length ≤ fuel) :
    runToReturn base fuel cpu = some (out, events) := by
  induction execution generalizing fuel with
  | nil => simp at returned
  | @step s result instruction instructions seen fetched grants rest ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      cases instructions with
      | nil =>
        cases rest
        have atReturn : instruction.retiredReturn = true := Option.some.inj returned
        rw [List.append_nil]
        exact runToReturn_end (fetch base) fuel s instruction fetched grants atReturn
      | cons next remaining =>
        change (instruction :: (next :: remaining).dropLast).all _ = true at body
        simp only [List.all_cons, Bool.and_eq_true] at body
        have before : instruction.retiredReturn = false := nonReturn body.1
        have tailRoom : (next :: remaining).length ≤ fuel := Nat.le_of_succ_le_succ room
        have tailBody : ((next :: remaining).dropLast).all (fun instruction => !instruction.retiredReturn) = true :=
          body.2
        have tailReturn : (next :: remaining).getLast?.map Op.retiredReturn = some true := returned
        exact runToReturn_more (fetch base) fuel s instruction fetched grants before result seen
          (ih tailReturn tailBody tailRoom)

end Crypto.Keccak256.RISCV64
