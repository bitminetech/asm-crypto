import Proofs.ChaCha20.X86Block
import Proofs.Keccak256.X86Path

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Keccak256 (CodeLoaded fetchBytes decodedBytes instructionAt)

def decodeAt (off : Nat) : Option Instr := instructionAt blockCode off

def linear : Op → Bool
  | .vload .. | .vstore .. | .vmovg .. | .vmovgld .. | .vmov .. |
    .vbin .. | .vshifti .. | .vshiftdq .. | .vshuf .. => true
  | op => Crypto.Keccak256.X86_64.sequential op

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem linear_pc (i : Instr) (s : Cpu) (straight : linear i.op = true)
    (success : (step i s).ms = none) : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  have live := Crypto.Keccak256.X86_64.step_live_before i s success
  rcases i with ⟨op, len⟩
  cases op <;>
    try exact Crypto.Keccak256.X86_64.sequential_pc _ _ straight success
  all_goals
    simp only [Instr.op, Instr.len, step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true,
      if_false, Bool.not_false, Bool.and_true] at success ⊢
  all_goals repeat' split
  all_goals repeat' split at success
  all_goals simp_all [Cpu.setRip, Cpu.halt, Cpu.withSimd]
  all_goals split <;> simp_all [Cpu.setRip, Cpu.halt]

inductive AddressPath (base : Val) : Cpu → List Instr → Cpu → Prop where
  | nil (s : Cpu) : AddressPath base s [] s
  | step {s out : Cpu} {off : Nat} {i : Instr} {tail : List Instr}
      (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
      (decoded : decodeAt off = some i)
      (rest : AddressPath base (X86.step i s) tail out) : AddressPath base s (i :: tail) out

theorem AddressPath.append {base : Val} {s mid out : Cpu} {head tail : List Instr}
    (first : AddressPath base s head mid) (rest : AddressPath base mid tail out) :
    AddressPath base s (head ++ tail) out := by
  induction first with
  | nil => exact rest
  | step pc fits code _ ih => exact .step pc fits code (ih rest)

def checkedFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail => (decide (decodeAt off = some i ∧ off < 2 ^ 64) &&
      (tail.isEmpty || linear i.op)) && checkedFragment (off + i.len) tail

theorem fragment_path {base : Val} {s : Cpu} {off : Nat} {code : List Instr}
    (checked : checkedFragment off code = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (complete : (execute code s).ms = none) : AddressPath base s code (execute code s) := by
  induction code generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkedFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    refine .step pc checked.1.1.2 checked.1.1.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons j tail =>
      have live := Crypto.Keccak256.X86_64.run_live_before (j :: tail) (step i s) complete
      have address := linear_pc i s checked.1.2 live
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at address
      exact ih checked.2 address complete

def doubleRoundCode : List Instr := doubleOps.flatMap VecOp.instructions ++ controlCode
def loopPath (n : Nat) : List Instr := (List.replicate n doubleRoundCode).flatten
def finishCode : List Instr := feedCode ++ stores ++ [returnInstr]
def blockPath : List Instr := (setupCode ++ loopPath 10) ++ finishCode

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem fragments_checked :
    checkedFragment 0 setupCode = true ∧
    checkedFragment roundStart doubleRoundCode = true ∧
    checkedFragment finishStart finishCode = true := by decide +kernel

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem loop_path (n : Nat) (bounded : n ≤ 10) {base : Val} (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 roundStart) (live : s.stopped = false)
    (timer : s.regs.get .rax = BitVec.ofNat 64 n) (canonicalEntry : canonical s.rip = true) :
    AddressPath base s (loopPath n) (runLoop n s) := by
  induction n generalizing s with
  | zero => exact .nil s
  | succ n ih =>
    let body := runRound s
    let next := turn s
    have stable := round_frame s live
    change vectorStable body = vectorStable s ∧ body.rip = s.rip + 238#64 ∧ body.stopped = false at stable
    have registers : body.regs = s.regs :=
      (show (vectorStable body).regs = (vectorStable s).regs from congrArg Cpu.regs stable.1)
    have tick := control_effect body n (by omega) stable.2.2 (by rw [registers, timer])
      (by rw [stable.2.1, BitVec.add_sub_cancel]; exact canonicalEntry)
    change next = _ at tick
    have nextLive : next.stopped = false := by rw [tick]; exact stable.2.2
    have turnCode : execute doubleRoundCode s = next := by rw [doubleRoundCode, execute_append]; rfl
    have first := fragment_path fragments_checked.2.1 pc
      (show (execute doubleRoundCode s).ms = none by rw [turnCode]; exact live_ms nextLive)
    rw [turnCode] at first
    cases n with
    | zero =>
      simpa only [loopPath, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, runLoop] using first
    | succ n =>
      have back : next.rip = s.rip := by
        rw [tick]
        change body.rip + (if n + 1 = 0 then 8#64 else -238#64) = _
        rw [if_neg (by omega), stable.2.1]
        simp [BitVec.add_assoc]
      have count : next.regs.get .rax = BitVec.ofNat 64 (n + 1) := by
        rw [tick]
        change (body.regs.set .rax (BitVec.ofNat 64 (n + 1))).get .rax = _
        rw [Regs.get_set_same]
      have later := ih (by omega) next (back.trans pc) nextLive count (by rwa [back])
      simpa only [loopPath, List.replicate_succ, List.flatten_cons, runLoop] using first.append later

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4700000 in
theorem block_path {base : Val} (s : Cpu) (pc : s.rip = base) (entry : BlockEntry s) :
    AddressPath base s blockPath (runBlock s) := by
  let start := execute setupCode s
  let mixed := runLoop 10 start
  have init := setup_effect s entry.live entry.constantBytes
  have initPC : start.rip = base + BitVec.ofNat 64 roundStart := by
    rw [init.2.2.2.2.1, pc]
    rfl
  have first := fragment_path fragments_checked.1
    (show s.rip = base + BitVec.ofNat 64 0 by simpa using pc)
    (live_ms init.2.2.2.2.2.2.1)
  have counter : start.regs.get .rax = BitVec.ofNat 64 10 := by
    rw [init.2.2.2.2.2.1, Regs.get_set_same]
  have canonicalStart : canonical start.rip = true := by
    rw [init.2.2.2.2.1]
    exact entry.roundPC
  have work := loop_path 10 (by decide) start initPC init.2.2.2.2.2.2.1 counter canonicalStart
  have result := loop_effect 10 (by decide) start init.2.2.2.2.2.2.1 counter canonicalStart
  have finalPC : mixed.rip = base + BitVec.ofNat 64 finishStart := by
    rw [result.2.1, initPC]
    simp [roundStart, finishStart, BitVec.add_assoc]
  have lastStep (t : Cpu) : execute [returnInstr] t = step returnInstr t := rfl
  have finishExec : execute finishCode mixed = runBlock s := by
    rw [finishCode, execute_append, execute_append, lastStep]
    rfl
  have closing := fragment_path fragments_checked.2.2 finalPC
    (show (execute finishCode mixed).ms = none by rw [finishExec]; exact live_ms (block_serial s entry).live)
  rw [finishExec] at closing
  exact (first.append work).append closing

def loaded (base : Val) (s : Cpu) : Prop :=
  CodeLoaded (fun addr => UInt8.ofBitVec (s.mem.read addr)) base blockInstructions

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let expected ← decodeAt (s.rip - base).toNat
  decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read addr)) s.rip expected.len)

set_option maxRecDepth 8192 in
theorem fetch_loaded {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (code : loaded base s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt off = some i) : fetch base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative]
  change (decodeAt off).bind (fun expected =>
    decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read addr)) s.rip expected.len)) = _
  rw [parsed, Option.bind_some, pc]
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, decoded, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨range⟩ := decodedBytes decoded present
  exact range.fetch_code code

end Crypto.ChaCha20.X86_64
