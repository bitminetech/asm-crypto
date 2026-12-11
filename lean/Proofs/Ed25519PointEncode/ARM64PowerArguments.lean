import Proofs.Ed25519PointEncode.ARM64Entry
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)

def powerEntry (s : State) := linkedBranch (runDecoded powerArgs (saved s))
  (BitVec.ofNat 64 powerOffset - 52#64)

structure PowerArguments (s out : State) : Prop where
  inverse : out.readReg64 .x2 = s.sp - 192#64
  z : out.readReg64 .x0 = s.readReg64 .x0 + 64#64
  exponent : out.readReg64 .x1 = s.pc + 2072#64
  destination : out.readReg64 .x19 = s.readReg64 .x1
  point : out.readReg64 .x20 = s.readReg64 .x0
  stack : out.sp = s.sp - 192#64
  pc : out.pc = s.pc + 944#64
  link : out.readReg64 .lr = s.pc + 56#64
  memory : out.mem = frameMem s 96#64
  live : out.status = s.status

private def powerSite (s : State) := linkedBranch (runDecoded powerArgs s)
  (BitVec.ofNat 64 powerOffset - 52#64)

private theorem saved_values {base : Word} (c : Invocation base) :
    let out := saved c.cpu
    out.readReg64 .x0 = c.cpu.readReg64 .x0 ∧ out.readReg64 .x1 = c.cpu.readReg64 .x1 ∧
      out.pc = c.cpu.pc + 32#64 ∧ out.sp = c.cpu.sp - 192#64 ∧
      out.mem = frameMem c.cpu 96#64 ∧ out.status = c.cpu.status := by
  rw [c.saved_effect]
  simp (config := {decide := true}) [enteredState, reserveLocals, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem powerSite_values (s : State) :
    let out := powerSite s
    out.readReg64 .x2 = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x0 + 64#64 ∧
      out.readReg64 .x1 = s.pc + 2040#64 ∧ out.readReg64 .x19 = s.readReg64 .x1 ∧
      out.readReg64 .x20 = s.readReg64 .x0 ∧ out.sp = s.sp ∧ out.pc = s.pc + 912#64 ∧
      out.readReg64 .lr = s.pc + 24#64 ∧ out.mem = s.mem ∧ out.status = s.status := by
  have argsCode : powerArgs = [
      .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
      .addSubImm .W64 .ADD .x0 .x20 64#12 false, .adr false .x1 2028#64,
      .addSubImm .W64 .ADD .x2 .sp 0#12 false] := rfl
  simp (config := {decide := true}) [powerSite, argsCode, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub,
    addWithCarry64_add, powerOffset, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem powerEntry_arguments {base : Word} (c : Invocation base) :
    PowerArguments c.cpu (powerEntry c.cpu) := by
  have shape : powerEntry c.cpu = powerSite (saved c.cpu) := rfl
  rw [shape]
  obtain ⟨x0, x1, pc, sp, mem, live⟩ := saved_values c
  obtain ⟨u2, u0, u1, u19, u20, usp, upc, ulr, umem, ulive⟩ := powerSite_values (saved c.cpu)
  refine ⟨u2.trans sp, u0.trans (congrArg (· + 64#64) x0), ?_, u19.trans x1,
    u20.trans x0, usp.trans sp, ?_, ?_, umem.trans mem, ulive.trans live⟩
  · rw [u1, pc, BitVec.add_assoc]; rfl
  · rw [upc, pc, BitVec.add_assoc]; rfl
  · rw [ulr, pc, BitVec.add_assoc]; rfl

private theorem saved_region {base : Word} (c : Invocation base) (p : Word)
    (offset : (p - (c.cpu.sp - 96#64)).toNat < 96) :
    (stackRegion c.cpu).Contains p := by
  let j := (p - (c.cpu.sp - 96#64)).toNat
  have baseEq : (stackRegion c.cpu).base + 352#64 = c.cpu.sp - 96#64 := by
    change c.cpu.sp - 448#64 + 352#64 = c.cpu.sp - 96#64
    bv_omega
  have where_ : p = (stackRegion c.cpu).base + BitVec.ofNat 64 (352 + j) := by
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 352 = 352#64 from rfl, ← BitVec.add_assoc, baseEq]
    exact (address_reconstruct _ _).symm
  rw [where_]
  exact caller_region_contains_offset _ c.stackValid _ (by change 352 + j < 448; omega)

theorem powerEntry_preserves_outside {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬ (stackRegion c.cpu).Contains p) :
    (powerEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(powerEntry_arguments c).memory, frameMem]
  apply writeWords_outside
  by_contra! inside
  exact outside (saved_region c p inside)

end Crypto.Ed25519.PointEncode.ARM64
