import Proofs.Secp256k1Sign.ARMSeedRead

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State Memory)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite writeWords_canRead)
open Crypto.ARM64.Imported (runDecoded canRead_cells_eq canWrite_write64)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runDecoded

variable {fast os base a s} {m n : Memory} {p sp : BitVec 64}

theorem write_permission (h : n.perm = m.perm) (p : BitVec 64) (j : Nat) :
    n.canWrite p j = m.canWrite p j := by
  unfold Memory.canWrite
  induction j generalizing p with
  | zero => rfl
  | succ j ih => simp only [Memory.allPerm,h,ih (p + 1#64)]

theorem block_permission (h : n.perm = m.perm) (w : WriteBlock m p) : WriteBlock n p := by
  obtain ⟨a,b,c,d⟩ := w
  constructor <;> rw [write_permission h] <;> assumption

theorem read_locals (same : ∀ q, 1000 ≤ (q - sp).toNat → n.cells q = m.cells q)
    (clear : ClearOfLocals p sp) (read : Reads m p) : Reads n p := by
  intro i
  rw [canRead_cells_eq _ m _ _]
  · exact read i
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same _ (clear ⟨_,by omega⟩)

theorem SeedRead.write (h : SeedRead fast os base a s) (off : Nat) (fit : off + 8 ≤ 1000) :
    s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8 = true := by
  have w := h.context.scalar.point.mul.window
  have p := (w.permit (w.toSpace.slot off 8 fit)).2
  simpa only [BitVec.add_zero] using Crypto.ARM64.Imported.caller_region_write _ _ p.valid p.write
    0 8 (Nat.le_refl 8)

theorem SeedRead.pad_ready (h : SeedRead fast os base a s) :
    (scalarState s).spAligned = true ∧
    (scalarState s).mem.canWrite ((scalarState s).sp + 184#64) 8 = true := by
  constructor
  · unfold State.spAligned
    rw [h.prepared.stack]
    exact h.context.writes.align
  · rw [write_permission h.prepared.slots.permissions,h.prepared.stack]
    exact h.write 184 (by decide)

theorem SeedRead.pad (h : SeedRead fast os base a s) : SeedPadded (scalarState s) (secondState s) :=
  pad_effect _ h.pad_ready.1 h.pad_ready.2

theorem SeedRead.padding (h : SeedRead fast os base a s) :
    (secondState s).mem.perm = s.mem.perm := by
  rw [h.pad.memory,← h.prepared.slots.permissions]
  funext q
  simp [Memory.write64]

theorem SeedRead.encoded (h : SeedRead fast os base a s) :
    WriteBlock (secondState s).mem (SeedWrite.target (secondState s)) := by
  rw [SeedWrite.target,h.pad.stack,h.prepared.stack]
  exact block_permission h.padding (h.context.scalar.write_slot 153 (by decide))

theorem SeedRead.emit (h : SeedRead fast os base a s) :
    SeedWrite.Written (secondState s) (thirdState s) :=
  SeedWrite.emit_effect _ h.encoded

theorem SeedRead.source (h : SeedRead fast os base a s) :
    Reads (thirdState s).mem ((thirdState s).readReg64 .x19) := by
  have key : (secondState s).readReg64 .x19 = s.readReg64 .x19 := by
    rw [← h.prepared.key]
    simp [State.readReg64,h.pad.regs]
  rw [h.emit.memory,h.emit.key,key,h.pad.memory]
  have read : Reads (scalarState s).mem (s.readReg64 .x19) := by
    apply read_locals _ h.key h.keyRead
    intro q hq
    apply h.prepared.slots.outside
    bv_omega
  intro j
  apply writeWords_canRead
  exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (read j)

theorem SeedRead.inputs (h : SeedRead fast os base a s) : SeedInputs s := by
  refine ⟨h.key,h.hash,h.digest,h.context.scalar.write_slot 424 (by decide),h.reduced,
    h.pad_ready.1,h.pad_ready.2,h.encoded,h.source,?_⟩
  rw [h.emit.stack,h.pad.stack,h.prepared.stack]
  apply block_permission _ (h.context.scalar.write_slot 121 (by decide))
  rw [h.emit.memory,← h.padding]
  funext q
  simp

end Crypto.Secp256k1.Sign.ARM64
