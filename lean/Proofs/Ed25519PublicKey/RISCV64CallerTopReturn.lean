import Proofs.Ed25519PublicKey.RISCV64CallerEncodeReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions FrameSlot frameSlots)

set_option maxRecDepth 8192 in
theorem callerPublicKeyReturn_fromMemory {s : CPU} {base : Addr}
    (text : CallerText publicKeyInstructions base 96 s) (pc : s.pc = base + 62#64) (even : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 192#64) 104) :
    SegmentAccess publicKeyReturnImage publicKeyReturnCode s (execute publicKeyReturnCode s) := by
  have split : publicKeyInstructions.take 26 ++ publicKeyReturnImage = publicKeyInstructions := List.take_append_drop _ _
  let zero := (Crypto.Poly1305.RISCV64.scalar (.addi 10 0 0#64) 2).step s
  have sp : zero.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [zero, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have data : dataEvents publicKeyReturnCode s = dataEvents (callerLeave 192) zero := rfl
  have grant (a : Access) (h : a ∈ dataEvents publicKeyReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [data, callerLeaveData, sp] at h
    obtain ⟨slot, found, eq⟩ := List.mem_map.mp h
    have fit := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot found)
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 192 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact frame.readWord (8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base (publicKeyInstructions.take 26) publicKeyReturnImage []
    publicKeyReturnCode pc (by rw [pc]; exact forwardEven base 62 even (by decide))
    (by rw [List.append_nil, split]; exact text.loaded) 96 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

structure CallerTopReturn (s : CPU) : Prop where
  placement : SegmentAccess publicKeyReturnImage publicKeyReturnCode (publicKeyEncoded s) (publicKeyReturned s)
  path : BorrowedPhase (publicKeyScope s).protected s (publicKeyReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem publicKeyTopReturn_fromCaller {s : CPU} (entry : PublicKeyEntryMemory s)
    (d : CallerEncoderDispatch s) (encoded : PointCoreABI (publicKeyEncodeEntry s) (publicKeyEncoded s))
    (ran : BorrowedPhase (publicKeyScope s).protected (publicKeyEncodeEntry s) (publicKeyEncoded s))
    (read : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (rights : ScopedPermissions (publicKeyScope s) s.mem) : CallerTopReturn s := by
  let u := publicKeyEncoded s
  let floor := s.reg 2#5 - 1664#64
  have whole : BorrowedPhase (publicKeyScope s).protected s u := d.path.trans ran
  have source : CallerText publicKeyInstructions s.pc 96 s :=
    ⟨entry.text, entry.textRAM, entry.executable, by decide +kernel⟩
  have code : CallerText publicKeyInstructions s.pc 96 u := by
    obtain ⟨_, path⟩ := whole
    exact source.native path
  have stack : u.reg 2#5 = reservedStack s 192 := encoded.stack.trans d.stack
  have ret : u.pc = s.pc + 62#64 := encoded.returns.trans d.ret
  have position : u.reg 2#5 + 192#64 = floor + BitVec.ofNat 64 1552 := by
    rw [stack, reservedStack]
    simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saved : PointByteArea u (u.reg 2#5 + 192#64) 104 := by
    rw [position]
    obtain ⟨_, path⟩ := whole
    exact ((rootStackArea entry read).slice 1552 104 (by decide) (by decide) (by decide)).copy
      path.permissions path.keepsRead
  have restore := callerPublicKeyReturn_fromMemory code ret entry.pcEven saved
  have finish := borrowedSegmentFromPermissions restore (by decide +kernel) (by decide +kernel) publicKeyReturn_decode
    (rights.preserved whole.permissions)
  exact ⟨restore, whole.trans finish⟩

end Crypto.Ed25519.PublicKey.RISCV64
