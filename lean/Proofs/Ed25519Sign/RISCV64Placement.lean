import Proofs.Ed25519Sign.RISCV64CopyR
import Proofs.Ed25519FePow.RISCV64FreshFragments

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.Keccak256 (byteLength)

def frameBase (s : CPU) := s.reg 2#5 - 1952#64

private theorem slotFits (slot : FrameSlot) (seen : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot seen)

private theorem slotAddress (root : CPU) : savedBase root = frameBase root + 1840#64 := by
  unfold savedBase frameBase
  bv_omega

private theorem copyAddress (root : CPU) : root.reg 2#5 - 592#64 + 64#64 = frameBase root + 1424#64 := by
  unfold frameBase
  bv_omega

private theorem copyEventGrants {root s : CPU}
    (stack : ByteArea s (frameBase root) 1952) (signature : ByteArea s (root.reg 12#5) 64)
    (parentStack : s.reg 2#5 = root.reg 2#5 - 592#64) (output : s.reg 9#5 = root.reg 12#5)
    (a : Access) (seen : a ∈ dataEvents copyR s) : a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have src : ByteArea s (s.reg 2#5 + 64#64) 32 := by
    rw [parentStack, copyAddress]
    exact stack.slice 1424 32 (by decide) (by decide) (by decide)
  have dst : ByteArea s (s.reg 9#5) 64 := by rwa [output]
  rw [copy_data] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [BitVec.add_zero] using src.readWord 0 (by decide) (by decide)
  · simpa only [BitVec.add_zero] using dst.writeWord 0 (by decide) (by decide)
  · simpa only [BitVec.add_assoc] using src.readWord 8 (by decide) (by decide)
  · exact dst.writeWord 8 (by decide) (by decide)
  · simpa only [BitVec.add_assoc] using src.readWord 16 (by decide) (by decide)
  · exact dst.writeWord 16 (by decide) (by decide)
  · simpa only [BitVec.add_assoc] using src.readWord 24 (by decide) (by decide)
  · exact dst.writeWord 24 (by decide) (by decide)

set_option maxRecDepth 16000 in
theorem callerPlacement {root s : CPU} {seg : Segment} {base : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength seg.leading)) (aligned : s.pc.toNat % 2 = 0)
    (text : loaded (image ++ [fetchSuffix]) base s) (map : RAMWindow base extent)
    (exec : s.mem.canExec base extent = true)
    (stack : ByteArea s (frameBase root) 1952) (signature : ByteArea s (root.reg 12#5) 64)
    (initialStack : seg = .save → s.reg 2#5 = root.reg 2#5)
    (workingStack : seg = .restore ∨ seg = .copySignature → s.reg 2#5 = root.reg 2#5 - 592#64)
    (output : seg = .copySignature → s.reg 9#5 = root.reg 12#5) : Placement seg base s := by
  have frameSave : ByteArea s (savedBase root) 104 := by
    rw [slotAddress]
    exact stack.slice 1840 104 (by decide) (by decide) (by decide)
  have grant (a : Access) (seen : a ∈ dataEvents seg.code s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    cases seg
    case save =>
      rw [show Segment.save.code = save from rfl, save_data] at seen
      obtain ⟨slot, member, rfl⟩ := List.mem_map.mp seen
      have small := slotFits slot member
      have pos : savedBase s = savedBase root := by unfold savedBase; rw [initialStack rfl]
      rw [pos]
      exact frameSave.writeWord (8 * slot.index) (by omega) (by omega)
    case restore =>
      rw [show Segment.restore.code = restore from rfl, restore_data] at seen
      obtain ⟨slot, member, rfl⟩ := List.mem_map.mp seen
      have small := slotFits slot member
      have pos : s.reg 2#5 + 480#64 = savedBase root := by
        rw [workingStack (.inl rfl)]
        unfold savedBase
        bv_omega
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, pos]
      exact frameSave.readWord (8 * slot.index) (by omega) (by omega)
    case call stage =>
      have empty : dataEvents (Segment.call stage).code s = [] := by cases stage <;> rfl
      rw [empty] at seen
      exact False.elim (List.not_mem_nil seen)
    case copySignature =>
      rw [copyR_decode] at seen
      exact copyEventGrants stack signature (workingStack (.inr rfl)) (output rfl) a seen
  exact ⟨pc, aligned, text, map, exec, fun a h => (grant a h).1, fun a h => (grant a h).2⟩

#print axioms callerPlacement

end Crypto.Ed25519.Sign.RISCV64
