import Proofs.SHA512OneShot.RISCV64CallerPaddingSail
import Proofs.SHA512OneShot.RISCV64CompressorAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (savedBase reservedStack aligned_add)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm ScopedPermissions)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private theorem writeSpanFromBytes (m : Arm64.Memory) (root : Addr) (bound : Nat)
    (write : ∀ k < bound, m.canWrite (root + BitVec.ofNat 64 k) 1 = true)
    (off len : Nat) (fit : off + len ≤ bound) :
    m.canWrite (root + BitVec.ofNat 64 off) len = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    (allPerm_true_iff _ _ _ _).mp (write (off + j) (by omega)) 0 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem fixedBufferCompressorMemory {base : Addr} (call : Invocation base) {run : CPU}
    (pc : run.pc = base + 704#64) (frame : localBase run = call.floor)
    (hash : run.reg 10#5 = call.floor + 864#64) (input : run.reg 11#5 = call.floor + 936#64)
    {events} (path : Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace call.memory.scope.protected call.view events run) :
    CompressorMemory run 1 := by
  let s := call.view
  let root := call.floor
  have table : run.pc + 1536#64 = base + 2240#64 := by rw [pc, BitVec.add_assoc]; rfl
  have save : savedBase run = root + 640#64 := (local_saved_base run).symm.trans (congrArg (· + 640#64) frame)
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  have frameEven : root.toNat % 8 = 0 := by
    have h : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (s.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have text := (call.codeSlice Crypto.SHA512SeedImage.RISCV64.blocks 704 1536 (by decide) (by decide)
    (by decide +kernel) call.caller.code.blocksCode).native path
  have write (p : Addr) (n : Nat) : run.mem.canWrite p n = s.mem.canWrite p n :=
    allPerm_eq_of_perm path.permissions _ _ _
  have frameRead (k : Nat) (h : k < 1184) : run.mem.canRead (root + BitVec.ofNat 64 k) 1 = true :=
    path.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl
      (caller_region_contains_offset _ call.caller.memory.frameValid k h)))))
  have frameWrite (k : Nat) (h : k < 1184) : run.mem.canWrite (root + BitVec.ofNat 64 k) 1 = true := by
    rw [write]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _ call.caller.memory.frameValid k h))
  have writeSpan := writeSpanFromBytes run.mem root 1184 frameWrite
  refine ⟨pc.symm ▸ text, ?_, frame.symm ▸ frameRAM.prefix (by change 752 ≤ 1184; decide), frame.symm ▸ frameEven, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc, BitVec.toNat_add]
    have h := call.caller.imageAligned
    change (base.toNat + 704) % 2^64 % 2 = 0
    omega
  · intro j h
    rw [frame]
    exact frameRead j (by omega)
  · intro j h
    rw [frame]
    exact frameWrite j (by omega)
  · rw [save]
    exact writeSpan 640 104 (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hash]
      exact frameRAM.offset (k := 864) (size := 64) (by change 864 + 64 ≤ 1184; decide) (by decide)
    · rw [hash]
      exact aligned_add _ _ frameEven (by decide)
    · intro i fit
      rw [hash]
      apply shaReadFromBytes
      intro j hj
      rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact frameRead _ (by omega)
  · intro i fit
    rw [hash, wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 864 = 864#64 from rfl, ← BitVec.ofNat_add]
    exact writeSpan _ 8 (by omega)
  · rw [table]
    refine ⟨call.imageWindow.offset (k := 2240) (size := 640) (by decide) (by decide), ?_, ?_⟩
    · exact aligned_add _ _ call.caller.imageAligned (by decide)
    · intro i fit
      apply shaReadFromBytes
      intro j hj
      rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2240 = 2240#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact path.keepsRead _ 1 (logical_read_one call.caller.memory
        (.inr (.inr (.inr (caller_region_contains_offset _ call.caller.memory.imageValid _
          (by change 2240 + (8 * i + j) < 2944; omega))))))
  · rw [input]
    exact frameRAM.offset (k := 936) (size := 128) (by change 936 + 128 ≤ 1184; decide) (by decide)
  · intro j h
    rw [input, BitVec.add_assoc, ← show BitVec.ofNat 64 936 = 936#64 from rfl, ← BitVec.ofNat_add]
    exact frameRead _ (by omega)

set_option maxRecDepth 8192 in
noncomputable def fixedBufferCompressorPlacement {base : Addr} (call : Invocation base) {run : CPU}
    (pc : run.pc = base + 704#64) (frame : localBase run = call.floor)
    (hash : run.reg 10#5 = call.floor + 864#64) (input : run.reg 11#5 = call.floor + 936#64)
    (block : Crypto.Reference.SHA512Block.Block) (operands : CompressorInput run [block])
    {events} (path : Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace call.memory.scope.protected call.view events run) :
    CompressorPlacement 1 run :=
  compressor_fromMemory run [block] (fixedBufferCompressorMemory call pc frame hash input path) operands
    (call.scoped.preserved path.permissions)

end Crypto.SHA512OneShot.RISCV64
