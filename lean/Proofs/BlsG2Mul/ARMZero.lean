import Proofs.BlsG2Mul.ARMCode
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG1Mul.ARMOne

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (writeWords)

def zeroCode (off : BitVec 12) : List Instr :=
  .addSubImm .W64 .ADD .x12 .sp off false ::
    List.replicate 9 (.stp .W64 .xzr .xzr (.PostIndex .x12 16))

structure ZeroDone (s out : State) (off : BitVec 12) : Prop where
  memory : out.mem = writeWords s.mem (s.sp + off.zeroExtend 64) (fun _ => 0) 18
  pc : out.pc = s.pc + 40
  stack : out.sp = s.sp
  live : out.status = s.status

private def pair := Arm64.Instr.stp .W64 .xzr .xzr (.PostIndex .x12 16)

private theorem zero_pair (s : State)
    (low : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x12+8) 8 = true) :
    let out := runDecoded [pair] s
    out.mem = (s.mem.write64 (s.readReg64 .x12) 0).write64 (s.readReg64 .x12+8) 0 ∧
    out.readReg64 .x12 = s.readReg64 .x12+16 ∧ out.pc = s.pc+4 ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at low high
  simp (config := {decide := true}) [pair, runDecoded, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, low, high]

private theorem zero_prefix (s : State) (n : Nat) (fits : n ≤ 9)
    (writes : ∀ i : _root_.Fin 18, s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    let out := runDecoded (List.replicate n pair) s
    out.mem = writeWords s.mem (s.readReg64 .x12) (fun _ => 0) (2*n) ∧
    out.readReg64 .x12 = s.readReg64 .x12+BitVec.ofNat 64 (16*n) ∧
    out.pc = s.pc+BitVec.ofNat 64 (4*n) ∧ out.sp = s.sp ∧ out.status = s.status := by
  induction n with
  | zero => simp [runDecoded,writeWords]
  | succ n ih =>
    let mid := runDecoded (List.replicate n pair) s
    obtain ⟨mem,ptr,pc,sp,live⟩ := ih (by omega)
    have next := zero_pair mid
      (by
        rw [mem,ptr,Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        rw [show BitVec.ofNat 64 (16*n) = BitVec.ofNat 64 (8*(2*n)) by congr 1; omega]
        exact writes ⟨2*n,by omega⟩)
      (by
        rw [mem,ptr,Crypto.HMACSHA256.ARM64.writeWords_canWrite,BitVec.add_assoc]
        change s.mem.canWrite (s.readReg64 .x12 + (BitVec.ofNat 64 (16*n) + BitVec.ofNat 64 8)) 8 = true
        rw [← BitVec.ofNat_add]
        rw [show BitVec.ofNat 64 (16*n+8) = BitVec.ofNat 64 (8*(2*n+1)) by congr 1; omega]
        exact writes ⟨2*n+1,by omega⟩)
    rw [List.replicate_succ',run_append]
    obtain ⟨mem', ptr', pc', sp', live'⟩ := next
    refine ⟨?_, ?_, ?_, sp'.trans sp, live'.trans live⟩
    · rw [mem',mem,ptr,show 2*(n+1) = (2*n+1)+1 by omega]
      simp only [writeWords]
      rw [show BitVec.ofNat 64 (16*n) = BitVec.ofNat 64 (8*(2*n)) by congr 1; omega]
      rw [BitVec.add_assoc]
      have address : BitVec.ofNat 64 (8*(2*n)) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8*(2*n+1)) := by
        rw [← BitVec.ofNat_add]
        congr 1
      exact congrArg (fun p => ((writeWords s.mem (s.readReg64 .x12) (fun _ => 0) (2*n)).write64
        (s.readReg64 .x12+BitVec.ofNat 64 (8*(2*n))) 0).write64 (s.readReg64 .x12+p) 0) address
    · rw [ptr',ptr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    · rw [pc',pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl

theorem zero_output (s : State) (off : BitVec 12)
    (writes : ∀ i : _root_.Fin 18, s.mem.canWrite (s.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    ZeroDone s (runDecoded (zeroCode off) s) off := by
  let head : Instr := .addSubImm .W64 .ADD .x12 .sp off false
  let mid := runDecoded [head] s
  have ptr : mid.readReg64 .x12 = s.sp + off.zeroExtend 64 := by
    simp (config := {decide := true}) [mid,head,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,State.writeReg,State.writeReg64,State.readReg,State.readReg64,Arm64.RegFile.read,
      Arm64.RegFile.write,State.advancePC,addWithCarry64_add]
  have w : ∀ i : _root_.Fin 18, mid.mem.canWrite (mid.readReg64 .x12+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    intro i
    rw [ptr]
    exact writes i
  obtain ⟨mem,_,pc,sp,live⟩ := zero_prefix mid 9 (by decide) w
  change ZeroDone s (runDecoded (List.replicate 9 pair) mid) off
  exact ⟨by rw [mem,ptr]; rfl, by rw [pc]; change s.pc+4+36 = _; rw [BitVec.add_assoc]; rfl, sp, live⟩

open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved preservesRegisters decoded_register_frame)

theorem zero_saved (s : State) (off : BitVec 12) :
    RegisterFrame nativeSaved s (runDecoded (zeroCode off) s) := by
  apply decoded_register_frame
  simp only [zeroCode, List.all_cons, List.all_replicate, Bool.and_eq_true, preservesRegisters]
  constructor <;> decide +kernel

#print axioms zero_saved
#print axioms zero_output
end Crypto.BlsG2Mul.ARM64
