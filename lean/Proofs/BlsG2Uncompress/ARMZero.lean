import Proofs.BlsG2Uncompress.ARMEntry
import Proofs.BlsG2Uncompress.Zero

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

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
    State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, low, high]

private theorem zero_prefix (s : State) (bound n : Nat) (fits : n ≤ bound)
    (writes : ∀ i : Fin (2*bound), s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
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

def zeroStart : ZeroSite → Nat
  | .infinityX => 0xd4
  | .infinityYZ => 0x108
  | .finiteZ => 0x208

def zeroBase : ZeroSite → Arm64.Reg
  | .infinityX | .infinityYZ => .x20
  | .finiteZ => .sp

def zeroCode (site : ZeroSite) :=
  addImm .x12 (zeroBase site) (BitVec.ofNat 12 site.offset) :: List.replicate site.pairs pair

theorem zero_shape (site : ZeroSite) :
    slice (zeroStart site) (zeroStart site + 4 + 4 * site.pairs) = zeroCode site := by
  cases site <;> decide +kernel

theorem zero_output (site : ZeroSite) (s : State)
    (writes : ∀ i : Fin site.words, s.mem.canWrite
      (site.dest (s.readReg64 .x20) s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (zeroCode site) s
    out.mem = writeWords s.mem (site.dest (s.readReg64 .x20) s.sp) (fun _ => 0) site.words ∧
      out.pc = s.pc + 4#64 + BitVec.ofNat 64 (4 * site.pairs) ∧ out.sp = s.sp ∧ out.status = s.status := by
  let head := addImm .x12 (zeroBase site) (BitVec.ofNat 12 site.offset)
  let mid := runDecoded [head] s
  have ptr : mid.readReg64 .x12 = site.dest (s.readReg64 .x20) s.sp := by
    cases site <;> simp (config := {decide := true}) [mid, head, zeroBase, ZeroSite.dest, ZeroSite.offset,
      addImm, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.advancePC, addWithCarry64_add]
  have writable : ∀ i : Fin site.words, mid.mem.canWrite
      (mid.readReg64 .x12 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [ptr]
    exact writes i
  obtain ⟨mem, _, pc, sp, live⟩ := zero_prefix mid site.pairs site.pairs (Nat.le_refl _) writable
  change _ ∧ _ ∧ _ ∧ _
  exact ⟨by rw [← show mid.mem = s.mem from rfl, ← ptr]; exact mem, pc, sp, live⟩

#print axioms zero_shape
#print axioms zero_output

end Crypto.BlsG2Uncompress.ARM64
