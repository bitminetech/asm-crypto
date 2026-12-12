import Proofs.Ed25519PublicKey.RISCV64CallerText
import Proofs.Ed25519Expand.RISCV64SetupSail

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText)

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff)

private theorem frameSlotIndex (slot : FrameSlot) (present : slot ∈ frameSlots) :
    slot.index < 13 := by
  have checked : frameSlots.all (fun ss => decide (ss.index < 13)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked slot present)

private theorem expandSave_stack (s : CPU) : (expandSave s).reg 2#5 = reservedStack s 64 := by
  unfold expandSave CPU.reg
  rw [(caller_enter_execution s 64).1]
  change (s.put 2#5 (reservedStack s 64)).reg 2#5 = reservedStack s 64
  simp

theorem expandSave_source (s : CPU) : (expandSave s).reg 10#5 = s.reg 10#5 := by
  unfold expandSave CPU.reg
  rw [(caller_enter_execution s 64).1]
  change (s.put 2#5 (reservedStack s 64)).reg 10#5 = s.reg 10#5
  simp (config := {decide := true}) [CPU.reg, CPU.put]

private theorem headerData (s : CPU) :
    dataEvents expandHeader s = [Access.write (s.reg 2#5) .double,
      .write (s.reg 2#5 + 8#64) .double, .write (s.reg 2#5 + 16#64) .double] := by
  simp (config := {decide := true}) [expandHeader, dataEvents, Op.step, Op.accesses, Crypto.Poly1305.RISCV64.scalar, Crypto.SHA512Block.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write]

private def copyData (src sp : Addr) : List Access :=
  [.read src .double, .write (sp + 24#64) .double,
    .read (src + 8#64) .double, .write (sp + 32#64) .double,
    .read (src + 16#64) .double, .write (sp + 40#64) .double,
    .read (src + 24#64) .double, .write (sp + 48#64) .double]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem copyData_eq (s : CPU) : dataEvents expandCopy s = copyData (s.reg 10#5) (s.reg 2#5) := by
  simp (config := {decide := true}) [expandCopy, Crypto.Ed25519.PublicKey.RISCV64.snapshotCode, Crypto.Ed25519.PublicKey.RISCV64.snapshotPair, copyData, dataEvents,
    Op.step, Op.accesses, Crypto.Poly1305.RISCV64.scalar, Crypto.SHA512Block.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write]

structure ExpandPrefixGrants (s : CPU) : Prop where
  frame : ∀ off < 176, off % 8 = 0 →
    (Access.write (reservedStack s 64 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  frameRAM : RAMWindow (reservedStack s 64) 176
  seed : ∀ off < 32, off % 8 = 0 →
    (Access.read (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  seedRAM : RAMWindow (s.reg 10#5) 32

theorem prefixSave_granted (s : CPU) (g : ExpandPrefixGrants s) (a : Access)
    (present : a ∈ dataEvents (callerEnter 64) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have small := frameSlotIndex slot member
  exact ⟨g.frame (64 + 8 * slot.index) (by omega) (by omega),
    g.frameRAM.offset (size := 8) (by omega) (by decide)⟩

private theorem writeGrantedPost (s t : CPU) (g : ExpandPrefixGrants s)
    (samePerm : ∀ p, t.mem.perm p = s.mem.perm p) (off : Nat) (small : off + 8 ≤ 176) (aligned : off % 8 = 0) :
    let a := Access.write (reservedStack s 64 + BitVec.ofNat 64 off) .double
    a.permitted t.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have old := g.frame off (by omega) aligned
  have permitted : (Access.write (reservedStack s 64 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
    simpa only [Access.permitted, Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm samePerm] using old
  exact ⟨permitted, g.frameRAM.offset (size := 8) (by omega) (by decide)⟩

theorem prefixHeader_granted (s : CPU) (g : ExpandPrefixGrants s) (a : Access)
    (present : a ∈ dataEvents expandHeader (expandSave s)) :
    a.permitted (expandSave s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [headerData, expandSave_stack] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  have permissions := execute_perm (callerEnter 64) s
  rcases present with rfl | rfl | rfl
  · simpa using writeGrantedPost s (expandSave s) g permissions 0 (by decide) (by decide)
  · exact writeGrantedPost s (expandSave s) g permissions 8 (by decide) (by decide)
  · exact writeGrantedPost s (expandSave s) g permissions 16 (by decide) (by decide)

theorem prefixCopy_granted (s : CPU) (g : ExpandPrefixGrants s) (a : Access)
    (present : a ∈ dataEvents expandCopy (expandHeaderRun (expandSave s))) :
    a.permitted (expandHeaderRun (expandSave s)).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let t := expandHeaderRun (expandSave s)
  have header := expandHeader_effect (expandSave s)
  have same (p : Addr) : t.mem.perm p = s.mem.perm p :=
    (execute_perm expandHeader (expandSave s) p).trans (execute_perm (callerEnter 64) s p)
  have read (off : Nat) (small : off + 8 ≤ 32) (align : off % 8 = 0) :
      let e := Access.read (s.reg 10#5 + BitVec.ofNat 64 off) .double
      e.permitted t.mem = true ∧ RAMWindow e.span.1 e.span.2 := by
    have old := g.seed off (by omega) align
    simp only [Access.permitted, Bool.and_eq_true] at old
    refine ⟨?_, g.seedRAM.offset (size := 8) (by omega) (by decide)⟩
    simp only [Access.permitted, Bool.and_eq_true]
    exact ⟨old.1, (execute_grants expandHeader (expandSave s) _ 8).2
      ((execute_grants (callerEnter 64) s _ 8).2 old.2)⟩
  rw [copyData_eq, header.seed, expandSave_source, header.stack, expandSave_stack, copyData] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using read 0 (by decide) (by decide)
  · exact writeGrantedPost s t g same 24 (by decide) (by decide)
  · exact read 8 (by decide) (by decide)
  · exact writeGrantedPost s t g same 32 (by decide) (by decide)
  · exact read 16 (by decide) (by decide)
  · exact writeGrantedPost s t g same 40 (by decide) (by decide)
  · exact read 24 (by decide) (by decide)
  · exact writeGrantedPost s t g same 48 (by decide) (by decide)

end Crypto.Ed25519.Expand.RISCV64
