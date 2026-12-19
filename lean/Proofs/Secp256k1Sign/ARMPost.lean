import Proofs.Secp256k1Sign.ARMScope

namespace Crypto.Secp256k1.Sign.ARM64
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

structure Published (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) : Prop where
  status : t.readReg64 .x0 = BitVec.ofNat 64 (expected s).status
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    t.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  platform : FinishPlatform s t
  frame : ∀ p, (borrowScope fast os base s).protected p → ¬ (borrowScope fast os base s).exclusive p →
    t.mem.cells p = s.mem.cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 64
  failure : (expected s).status ≠ 0 → ∀ i : Fin 64,
    t.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val)

variable {fast os base a } {s t u : State}

theorem Invocation.publish_result (c : Invocation fast os base a s) (cert : SignResult s t)
    (platform : FinishPlatform s t)
    (regs : CPUProjection t = CPUProjection u)
    (mem : SameCellsOn (borrowScope fast os base s).protected t.mem u.mem) :
    Published fast os base s u := by
  have reg (r : Arm64.Reg) : u.readReg64 r = t.readReg64 r := by
    simpa only [Crypto.ARM64.Imported.projection_read64] using
      (congrArg (fun q : State => q.readReg64 r) regs).symm
  have cell (p) (hit : (borrowScope fast os base s).protected p) :
      u.mem.cells p = t.mem.cells p := by
    exact (mem p hit).symm
  have valid : (resultBuffer s).Valid := c.area.valid
  have inside (i : Nat) (hi : i < 64) : (borrowScope fast os base s).protected (s.readReg64 .x2 + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have unchanged := fun bad (i : Fin 64) => (cell _ (inside i.val i.isLt)).trans (cert.unchanged bad i)
  refine ⟨(reg _).trans cert.status,(congrArg State.pc regs).symm.trans cert.pc,
    (congrArg State.sp regs).symm.trans cert.stack,fun i => (reg _).trans (cert.saved i),
    (congrArg State.status regs).symm.trans cert.live,
    unchanged,cert.length,?_,⟨(reg _).trans platform.x18,fun r lo hi =>
      (congrArg (fun q : State => q.readVReg128 r) regs).symm.trans (platform.vectors r lo hi),
      (congrArg State.fpsr regs).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 regs).symm.trans platform.tls⟩,?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro bytes h i
    have fit : i.val < 64 := by rw [← cert.length bytes h]; exact i.isLt
    exact (read8_of_cell _ (cell _ (inside i.val fit))).trans (cert.byte bytes h i)
  · intro p hp off
    exact (cell p hp).trans (cert.outside _ (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
      (caller_outside_delta _ valid p (fun hit => off (.inr hit))))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Result.status,Result.output] at nonzero ⊢

end Crypto.Secp256k1.Sign.ARM64
