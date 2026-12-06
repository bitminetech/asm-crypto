import Proofs.BlsG1AddAffine.ARMEmission

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure ZeroDone (s out : State) : Prop where
  memory : out.mem = writeWords s.mem (s.readReg64 .x19+96#64) (fun _ => 0) 6
  pc : out.pc = s.pc + 16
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

private theorem zero_prefix (s : State) (n : Nat) (fits : n ≤ 3)
    (writes : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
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

theorem zero_output (s : State)
    (writes : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x19+96#64+BitVec.ofNat 64 (8*i.val)) 8 = true) :
    ZeroDone s (runDecoded zeroZ s) := by
  let head := addImm .x12 .x19 96
  let mid := runDecoded [head] s
  have ptr : mid.readReg64 .x12 = s.readReg64 .x19+96#64 := by
    simp (config := {decide := true}) [mid,head,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,State.writeReg,State.writeReg64,State.readReg,State.readReg64,Arm64.RegFile.read,
      Arm64.RegFile.write,State.advancePC,addWithCarry64_add]
  have w : ∀ i : Fin 6, mid.mem.canWrite (mid.readReg64 .x12+BitVec.ofNat 64 (8*i.val)) 8 = true := by
    intro i
    rw [ptr]
    exact writes i
  obtain ⟨mem,_,pc,sp,live⟩ := zero_prefix mid 3 (by decide) w
  change ZeroDone s (runDecoded (List.replicate 3 pair) mid)
  exact ⟨by rw [mem,ptr]; rfl, by rw [pc]; change s.pc+4+12 = _; rw [BitVec.add_assoc]; rfl, sp, live⟩

theorem zero_field (m : Arm64.Memory) (dst : Word) :
    fieldValue (writeWords m dst (fun _ => 0) 6) dst = 0 := by
  have atWord (i : Fin 6) :=
    Crypto.HMACSHA256.ARM64.writeWords_word m dst (fun _ => 0#64) 6 i.val i.isLt (by decide)
  have first := atWord 0
  change (writeWords m dst (fun _ => 0) 6).read64 (dst+0#64) = 0 at first
  rw [BitVec.add_zero] at first
  have one : (writeWords m dst (fun _ => 0) 6).read64 (dst+8#64) = 0 := atWord 1
  have two : (writeWords m dst (fun _ => 0) 6).read64 (dst+16#64) = 0 := atWord 2
  have three : (writeWords m dst (fun _ => 0) 6).read64 (dst+24#64) = 0 := atWord 3
  have four : (writeWords m dst (fun _ => 0) 6).read64 (dst+32#64) = 0 := atWord 4
  have five : (writeWords m dst (fun _ => 0) 6).read64 (dst+40#64) = 0 := atWord 5
  change (Words.mk ((writeWords m dst (fun _ => 0) 6).read64 dst)
    ((writeWords m dst (fun _ => 0) 6).read64 (dst+8#64))
    ((writeWords m dst (fun _ => 0) 6).read64 (dst+16#64))
    ((writeWords m dst (fun _ => 0) 6).read64 (dst+24#64))
    ((writeWords m dst (fun _ => 0) 6).read64 (dst+32#64))
    ((writeWords m dst (fun _ => 0) 6).read64 (dst+40#64))).value = 0
  rw [first, one, two, three, four, five]
  decide +kernel

end Crypto.BlsG1AddAffine.ARM64
