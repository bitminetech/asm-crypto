import Proofs.SHA512.ARM64Copy
import Proofs.SHA512.InitCode
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.SHA512.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

def entryCode : List Arm64.Instr := [.adr false .x9 0x878#64]
def exitCode : List Arm64.Instr :=
  [.str .W64 .xzr (.Offset .x0 64#64), .moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]

def pairs : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => pairs n ++ arm64CopyPair (BitVec.ofNat 64 (16 * n))

theorem code_parts : ARM64Ops = entryCode ++ pairs 4 ++ exitCode := rfl

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

def armRun (s : Arm64.State) : Arm64.State := runDecoded ARM64Ops s

def buffer (s : Arm64.State) := s.readReg64 .x0
def pool (s : Arm64.State) := s.pc + 0x878#64
def readIV (s : Arm64.State) (i : Nat) := s.mem.read64 (pool s + BitVec.ofNat 64 (8 * i))
def outputWord (s : Arm64.State) (i : Nat) := if i < 8 then readIV s i else 0#64

structure Operands (s : Arm64.State) : Prop where
  read : ∀ i < 8, s.mem.canRead (pool s + BitVec.ofNat 64 (8 * i)) 8 = true
  write : ∀ i < 9, s.mem.canWrite (buffer s + BitVec.ofNat 64 (8 * i)) 8 = true
  separate : ∀ i < 8, ∀ j : Fin 8,
    72 ≤ (pool s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - buffer s).toNat

private structure CopyProgress (start now : Arm64.State) (count : Nat) : Prop where
  memory : now.mem = writeWords start.mem (buffer start) (readIV start) count
  source : now.readReg64 .x9 = pool start
  target : now.readReg64 .x0 = buffer start
  link : now.readReg64 .lr = start.readReg64 .lr
  stack : now.sp = start.sp
  status : now.status = start.status

private theorem setup (s : Arm64.State) : CopyProgress s (runDecoded entryCode s) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [runDecoded, entryCode, Arm64.execInstWithSvc,
      writeWords, pool, buffer, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.lr]

private theorem pair_number (s t : Arm64.State) (ops : Operands s) (n : Nat) (bound : n < 4)
    (progress : CopyProgress s t (2 * n)) :
    CopyProgress s (runDecoded (arm64CopyPair (BitVec.ofNat 64 (16 * n))) t) (2 * (n + 1)) := by
  have read (i : Nat) (hi : i < 8) : t.mem.canRead (pool s + BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [progress.memory]
    exact writeWords_canRead _ _ _ _ _ _ (ops.read i hi)
  have write (i : Nat) (hi : i < 9) : t.mem.canWrite (buffer s + BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [progress.memory, writeWords_canWrite]
    exact ops.write i hi
  have word (i : Nat) (hi : i < 8) :
      t.mem.read64 (pool s + BitVec.ofNat 64 (8 * i)) = readIV s i := by
    unfold readIV
    rw [progress.memory]
    exact read64_eq_of_cells _ (fun j =>
      writeWords_outside _ _ _ _ _ ((by omega : 8 * (2 * n) ≤ 72).trans (ops.separate i hi j)))
  have first : BitVec.ofNat 64 (16 * n) = BitVec.ofNat 64 (8 * (2 * n)) :=
    congrArg (BitVec.ofNat 64) (by omega)
  have second (p : BitVec 64) :
      p + BitVec.ofNat 64 (16 * n) + 8#64 = p + BitVec.ofNat 64 (8 * (2 * n + 1)) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (p + ·) (congrArg (BitVec.ofNat 64) (by omega))
  obtain ⟨mem, src, dst, lr, _, stack, status⟩ := arm64_copy_pair t (BitVec.ofNat 64 (16 * n))
    (by rw [progress.source, first]; exact read _ (by omega))
    (by rw [progress.source, second]; exact read _ (by omega))
    (by rw [progress.target, first]; exact write _ (by omega))
    (by rw [progress.target, second]; exact write _ (by omega))
  refine ⟨?_, src.trans progress.source, dst.trans progress.target, lr.trans progress.link, stack.trans progress.stack, status.trans progress.status⟩
  rw [mem, progress.target, progress.source, second, second, first, word (2 * n) (by omega), word (2 * n + 1) (by omega), progress.memory]
  have count : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [count]
  rfl

private theorem copy_all (s : Arm64.State) (ops : Operands s) (n : Nat) (bound : n ≤ 4) :
    CopyProgress s (runDecoded (pairs n) (runDecoded entryCode s)) (2 * n) := by
  induction n with
  | zero => exact setup s
  | succ n ih =>
    rw [pairs, run_append]
    exact pair_number s _ ops n (by omega) (ih (by omega))

private theorem finish (s : Arm64.State)
    (write : s.mem.canWrite (s.readReg64 .x0 + 64#64) 8 = true) :
    let out := runDecoded exitCode s
    out.mem = s.mem.write64 (s.readReg64 .x0 + 64#64) 0#64 ∧
      out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp only [Arm64.Reg.x0] at write
  simp (config := {decide := true}) [runDecoded, exitCode, Arm64.execInstWithSvc, Arm64.execStr,
    Arm64.execMoveWide, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.Reg.x0, Arm64.Reg.lr, write]

set_option maxRecDepth 8192 in
theorem arm_effect (s : Arm64.State) (ops : Operands s) :
    let out := armRun s
    out.mem = writeWords s.mem (buffer s) (outputWord s) 9 ∧
      out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let body := runDecoded (pairs 4) (runDecoded entryCode s)
  have first := copy_all s ops 4 (by decide)
  have allowed : body.mem.canWrite (body.readReg64 .x0 + 64#64) 8 = true := by
    rw [first.target, first.memory, writeWords_canWrite]
    exact ops.write 8 (by decide)
  obtain ⟨written, status, back, stack, live⟩ := finish body allowed
  unfold armRun
  rw [code_parts, run_append, run_append]
  refine ⟨?_, status, back.trans first.link, stack.trans first.stack, live.trans first.status⟩
  · have header (n : Nat) (bound : n ≤ 8) :
        writeWords s.mem (buffer s) (readIV s) n = writeWords s.mem (buffer s) (outputWord s) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [writeWords, ih (by omega), outputWord, if_pos (by omega : n < 8)]
    rw [written, first.memory, first.target, header 8 (by decide)]
    rfl

set_option maxRecDepth 8192 in
theorem arm_frame (s : Arm64.State) : RegisterFrame nativeSaved s (armRun s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

#print axioms arm_effect
end Crypto.SHA512.ARM64
