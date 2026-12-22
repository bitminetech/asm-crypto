import Proofs.Secp256k1Verify.ARMScope

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.HMACSHA256.ARM64
open PointAdd.ARM64 (fieldCode)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (KeepsBorrowed Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (savedRegister)
attribute [local irreducible] expected tested framed

structure Published (base : BitVec 64) (s t : State) : Prop where
  status : t.readReg64 .x0 = Verify.status (expected s)
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  unchanged : expected s = none → ∀ i : Fin 8,
    t.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val)
  result : ∀ b, expected s = some b → t.mem.read64 (s.readReg64 .x3) = Sign.bit64 b
  platform : FinishPlatform s t
  frame : ∀ p, (borrowScope base s).protected p → ¬ (borrowScope base s).exclusive p →
    t.mem.cells p = s.mem.cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 8
  failure : Verify.status (expected s) ≠ 0 → ∀ i : Fin 8,
    t.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val)

variable {base} {s t u : State}

theorem Invocation.publish_result (c : Invocation base s) (cert : VerifyResult s t)
    (platform : FinishPlatform s t)
    (regs : CPUProjection t = CPUProjection u)
    (mem : SameCellsOn (borrowScope base s).protected t.mem u.mem) :
    Published base s u := by
  have reg (r : Arm64.Reg) : u.readReg64 r = t.readReg64 r := by
    simpa only [Crypto.ARM64.Imported.projection_read64] using
      (congrArg (fun q : State => q.readReg64 r) regs).symm
  have cell (p) (hit : (borrowScope base s).protected p) :
      u.mem.cells p = t.mem.cells p := by
    exact (mem p hit).symm
  obtain ⟨v,cert,same⟩ := cert
  have valid : (resultBuffer s).Valid := c.outputArea.valid
  have inside (i : Nat) (hi : i < 8) : (borrowScope base s).protected (s.readReg64 .x3 + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have keep (p) (away : ¬ stackFootprint s p) : v.mem.cells p = s.mem.cells p := by
    rw [same p (fun hit => away (.inr hit))]
    exact framed_outside c.initial p (fun hit => away (.inl hit))
  have unchanged (bad : expected s = none) (i : Fin 8) :
      u.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val) = s.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 i.val) := by
    have hit := caller_region_contains_offset _ valid i.val i.isLt
    rw [cell _ (inside i.val i.isLt),cert.memory,bad,answer]
    exact keep _ (fun h => h.elim (fun y => c.outFrame _ ⟨y,hit⟩) (fun y => c.outWork _ ⟨y,hit⟩))
  refine ⟨(reg _).trans cert.status,(congrArg State.pc regs).symm.trans cert.pc,
    (congrArg State.sp regs).symm.trans cert.stack,fun i => (reg _).trans (cert.saved i),
    (congrArg State.status regs).symm.trans cert.live,
    unchanged,?_,⟨(reg _).trans platform.x18,fun r lo hi =>
      (congrArg (fun q : State => q.readVReg128 r) regs).symm.trans (platform.vectors r lo hi),
      (congrArg State.fpsr regs).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 regs).symm.trans platform.tls⟩,?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro b h
    have read : u.mem.read64 (s.readReg64 .x3) = t.mem.read64 (s.readReg64 .x3) :=
      Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i => cell _ (inside i.val i.isLt))
    rw [read,cert.memory,h,answer_read]
  · intro p hp off
    have away : 8 ≤ (p - s.readReg64 .x3).toNat := caller_outside_delta _ valid p (fun hit => off (.inr hit))
    rw [cell p hp,cert.memory,answer_away _ _ _ _ away]
    exact keep p (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Verify.status] at nonzero ⊢

end Crypto.Secp256k1.Verify.ARM64
