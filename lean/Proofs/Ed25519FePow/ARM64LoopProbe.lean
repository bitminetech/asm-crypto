import Proofs.Ed25519FePow.ARM64LoopStart
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Ed25519.PublicKey.ARM64
  (FieldAccess LinkedPath LinkedReplay field_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X25519.Mul.ARM64 (scratch)

structure ExponentTable (address : Word) (e : Nat) (s : Arm64.State) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (address + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 4, s.mem.read64 (address + BitVec.ofNat 64 (8 * i.val)) = exponentWord e i.val

def TableApart (address stack : Word) : Prop :=
  ∀ i : Fin 32, let p := address + BitVec.ofNat 64 i.val
    32 ≤ (p - (stack + 32#64)).toNat ∧ 64 ≤ (p - (stack - 64#64)).toNat

theorem ExponentTable.transport {address e s t}
    (table : ExponentTable address e s) (path : LinkedPath s t)
    (cells : ∀ i : Fin 32, let p := address + BitVec.ofNat 64 i.val; t.mem.cells p = s.mem.cells p) :
    ExponentTable address e t := by
  obtain ⟨_, trace⟩ := path
  refine ⟨fun i => trace.keepsReadable _ _ (table.read i), ?_⟩
  intro i
  refine (read64_eq_of_cells (address + BitVec.ofNat 64 (8 * i.val)) (fun j => ?_)).trans (table.words i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact cells ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

set_option maxRecDepth 8192 in
theorem square_keeps_table {s address} (access : FieldAccess .mul (squareEntry s)) (apart : TableApart address s.sp) :
    ∀ i : Fin 32, let p := address + BitVec.ofNat 64 i.val; (squared s).mem.cells p = s.mem.cells p := by
  have args : let t := squareEntry s
      t.readReg64 .x0 = s.sp + 32#64 ∧ t.readReg64 .x1 = s.sp + 32#64 ∧
        t.readReg64 .x2 = s.sp + 32#64 ∧ t.sp = s.sp ∧ t.mem = s.mem := by
    unfold squareEntry
    exact call_arguments s 32#12 _
  intro i
  let p := address + BitVec.ofNat 64 i.val
  have allowed := apart i
  have scratchAt : scratch (squareEntry s) = s.sp - 64#64 := by
    unfold scratch
    rw [args.2.2.2.1]
    rfl
  have keep := field_outside .mul (squareEntry s) access p
    (by rw [args.1]; exact allowed.1) (fun _ => by rw [scratchAt]; exact allowed.2)
  unfold squared
  exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells p) args.2.2.2.2)

theorem probe_keeps_saved (s : Arm64.State) (i : Fin 3) :
    let r := BitVec.ofNat 5 (19 + i.val)
    (powerChosen s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let r := BitVec.ofNat 5 (19 + i.val)
  have keep : ∀ i : Fin 3, (powerProbeLoad.all fun op =>
      Crypto.AES128CTR.ARM64.preservesRegisters (· == (19 + i.val)) op) = true := by decide +kernel
  have num : r.toNat = 19 + i.val := by
    change (BitVec.ofNat 5 (19 + i.val)).toNat = 19 + i.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have loaded : (powerLoaded s).readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (decoded_register_frame (· == (19 + i.val)) powerProbeLoad s (keep i)).regs r (by simp [num])
  have shifted : (powerShifted s).readReg64 (.gpr r) = (powerLoaded s).readReg64 (.gpr r) := by
    have small : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
    rcases small i with rfl | rfl | rfl <;> rfl
  have after : (powerChosen s).readReg64 (.gpr r) = (powerShifted s).readReg64 (.gpr r) := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  exact after.trans (shifted.trans loaded)

private theorem running_after {s t events} (trace : LinkedReplay s events t) : t.status = .Running := by
  induction trace with
  | nil _ live => exact live
  | step _ _ _ _ _ ih => exact ih

structure ProbeRun (base : Word) (s : Arm64.State) (i : Fin 255) (e : Nat) : Prop where
  square : SquareRun base s
  grants : ProbeInput i e (squared s)
  branch : (powerChosen (squared s)).pc = base + (if e.testBit i.val then 104#64 else 120#64)
  live : (powerChosen (squared s)).status = .Running
  stack : (powerChosen (squared s)).sp = s.sp
  path : LinkedPath s (powerChosen (squared s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run_probe {base address : Word} {s : Arm64.State} {i : Fin 255} {e : Nat}
    (start : LoopStart base s) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pointer : s.readReg64 .x21 = address) (table : ExponentTable address e s)
    (apart : TableApart address s.sp) :
    ProbeRun base s i e := by
  have square := run_square start
  have atSquare := table.transport square.path (square_keeps_table square.access apart)
  have index := (square.keeps 1).trans counter
  have ptr : (squared s).readReg64 .x21 = address := (square.keeps 2).trans pointer
  let word : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  have atAddress : exponentAddress (squared s) i = address + BitVec.ofNat 64 (8 * word.val) := by
    change (squared s).readReg64 .x21 + BitVec.ofNat 64 (8 * word.val) = _
    rw [ptr]
  have grants : ProbeInput i e (squared s) := by
    refine ⟨index, ?_, ?_⟩
    · rw [atAddress]
      exact atSquare.read word
    · rw [atAddress]
      exact atSquare.words word
  obtain ⟨_, squarePath⟩ := square.path
  have probe := powerProbe_replays base (squared s) i e grants square.result
    (squarePath.keepsCode start.wrapper) square.live
  obtain ⟨_, load⟩ := probe.load
  have path := square.path.trans ((LinkedPath.from load (by decide +kernel)).trans
    ((LinkedPath.from probe.shift (by decide +kernel)).trans (LinkedPath.from probe.branch (by decide +kernel))))
  have branch : (powerChosen (squared s)).pc = base + (if e.testBit i.val then 104#64 else 120#64) := by
    rw [(power_chosen _ i e grants).1, square.result, BitVec.add_assoc]
    split <;> rfl
  obtain ⟨events, trace⟩ := path
  exact ⟨square, grants, branch, running_after trace, (probe_keeps_stack _).trans square.stack, ⟨events, trace⟩⟩

end Crypto.Ed25519.FePow.ARM64
