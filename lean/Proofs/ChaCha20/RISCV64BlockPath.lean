import Proofs.ChaCha20.RISCV64Block
import Proofs.Keccak256.InstructionBytes
import Proofs.RISCV64.Execution

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (CodeLoaded fetchBytes decodedBytes instructionAt)

def decodeAt (off : Nat) : Option Op := instructionAt blockCode off

def Op.linear : Op → Bool
  | .core (.scalar i) => i.linear
  | .core (.jal ..) => false
  | _ => true

private theorem linear_pc (op : Op) (linear : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | addImmediateWord => rfl
  | core op =>
    cases op with
    | sub | lui => rfl
    | jal => simp [Op.linear] at linear
    | scalar i => exact i.linear_pc linear s

inductive AddressPath (base : Addr) : CPU → List Op → CPU → Prop where
  | nil (s : CPU) : AddressPath base s [] s
  | step {s out : CPU} {off : Nat} {op : Op} {tail : List Op}
      (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
      (parsed : decodeAt off = some op)
      (rest : AddressPath base (op.step s) tail out) : AddressPath base s (op :: tail) out

theorem AddressPath.append {base : Addr} {s mid out : CPU} {before after : List Op}
    (first : AddressPath base s before mid) (last : AddressPath base mid after out) :
    AddressPath base s (before ++ after) out := by
  induction first with
  | nil => exact last
  | step pc fits parsed _ ih => exact .step pc fits parsed (ih last)

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

theorem fragment_path {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off) :
    AddressPath base s ops (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    refine .step pc checked.1.1.2 checked.1.1.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons j tail =>
      have next := linear_pc op checked.1.2 s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
      exact ih checked.2 next

def scalarRound : List Op := (roundInstructions ++ controlCode).map (fun i => .core (.scalar i))

def loopPath (n : Nat) : List Op := (List.replicate n scalarRound).flatten

def blockPath : List Op := (saveCode ++ loadCode) ++ loopPath 10 ++ (feedCode ++ restoreCode)

set_option maxRecDepth 46000 in
set_option maxHeartbeats 120000000 in
theorem fragments_checked :
    checkFragment 0 (saveCode ++ loadCode) = true ∧
    checkFragment roundStart scalarRound = true ∧
    checkFragment feedStart (feedCode ++ restoreCode) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem block_path_count : blockPath.length = 1719 := by decide +kernel

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem execute_scalar (code : List Crypto.RISCV64.Instruction) (s : CPU) :
    execute (code.map fun i => .core (.scalar i)) s = Crypto.RISCV64.run code s := by
  induction code generalizing s with
  | nil => rfl
  | cons inst rest ih => exact ih (inst.step s)

private theorem execute_round (s : CPU) : execute scalarRound s = turn s := by
  rw [scalarRound, List.map_append, execute_append, execute_scalar, execute_scalar]
  rfl

set_option maxHeartbeats 4600000 in
theorem loop_path (n : Nat) (bounded : n ≤ 10) {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 roundStart)
    (timer : s.reg 6#5 = BitVec.ofNat 64 n) :
    AddressPath base s (loopPath n) (runLoop n s) := by
  induction n generalizing s with
  | zero => exact .nil s
  | succ n ih =>
    let body := Crypto.RISCV64.run roundInstructions s
    let next := turn s
    have h := fragment_path fragments_checked.2.1 pc
    rw [execute_round] at h
    have timerReg : protectedRegister 6#5 := by unfold protectedRegister; decide +kernel
    have frame := round_frame s 6#5 timerReg
    change body.mem = _ ∧ body.reg 6#5 = _ ∧ body.pc = _ at frame
    have shape := control_effect body n (by omega) (frame.2.1.trans timer)
    change next.pc = _ ∧ next.reg 6#5 = _ ∧ _ at shape
    cases n with
    | zero => simpa only [loopPath, List.replicate_succ, List.replicate_zero,
          List.flatten_cons, List.flatten_nil, List.append_nil, runLoop] using h
    | succ n =>
      have nextPC : next.pc = base + BitVec.ofNat 64 roundStart := by
        rw [shape.1, frame.2.2, pc]
        have width : BitVec.ofNat 64 (byteCount roundInstructions) = 628#64 := by decide +kernel
        simp [width, BitVec.add_assoc]
      have rest := ih (by omega) next nextPC shape.2.1
      simpa only [loopPath, List.replicate_succ, List.flatten_cons, runLoop] using h.append rest

set_option maxHeartbeats 3000000 in
theorem block_path {base : Addr} (s : CPU) (pc : s.pc = base) :
    AddressPath base s blockPath (runBlock s) := by
  let saved := execute saveCode s
  let loaded := execute loadCode saved
  let mixed := runLoop 10 loaded
  have prologue := fragment_path fragments_checked.1
    (show s.pc = base + BitVec.ofNat 64 0 by simpa using pc)
  rw [execute_append] at prologue
  have init := load_effect saved
  have savedPC : saved.pc = s.pc + 26#64 := by
    change (execute saveCode s).pc = _
    rw [save_effect]
  have start : loaded.pc = base + BitVec.ofNat 64 roundStart := by
    change (execute loadCode saved).pc = _
    rw [init.2.1, savedPC, pc]
    simp [roundStart, BitVec.add_assoc]
  have work := loop_path 10 (by decide) loaded start init.2.2.2.1
  have loop := loop_effect 10 (by decide) loaded init.2.2.2.1
  have endPC : mixed.pc = base + BitVec.ofNat 64 feedStart := by
    change (runLoop 10 loaded).pc = _
    rw [loop.2.1, start]
    simp [roundStart, feedStart, BitVec.add_assoc]
  have closing := fragment_path fragments_checked.2.2 endPC
  rw [execute_append] at closing
  exact (prologue.append work).append closing

def loaded (base : Addr) (s : CPU) : Prop :=
  CodeLoaded (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) base blockInstructions

def fetch (base : Addr) (s : CPU) : Option Op := do
  let instruction ← decodeAt (s.pc - base).toNat
  decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc instruction.width)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem fetch_loaded {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (code : loaded base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt off = some op) :
    fetch base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative]
  change (decodeAt off).bind (fun expect =>
    decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc expect.width)) = _
  rw [parsed, Option.bind_some, pc]
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, decoded, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  unfold blockCode at decoded
  obtain ⟨range⟩ := decodedBytes decoded present
  exact range.fetch_code code

end Crypto.ChaCha20.RISCV64
