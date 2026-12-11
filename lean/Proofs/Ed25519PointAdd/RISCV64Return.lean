import Proofs.Ed25519PointAdd.RISCV64Dispatch
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation
import Proofs.Ed25519PublicKey.RISCV64WideFrameEvents

namespace Crypto.Ed25519.PointAdd.RISCV64
set_option maxRecDepth 12000

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase borrowedSegmentFromPermissions
  segmentFromLoadedText forwardEven)
open Crypto.SHA512Block.RISCV64 (SegmentAccess wideLeave wideFrameOp wideLeave_effect frameOp)

def savedBase (s : CPU) := s.reg 2#5 - 112#64

def returned (s : CPU) : CPU := execute returnCode s

structure ReturnTail {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 442#64
  text : CallerText instructions base 502 s
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 688#64
  saved : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
    c.cpu.reg (frameSlot i.val).register

structure ReturnBoundary (initial input out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  stack : out.reg 2#5 = initial.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  memory : out.mem = input.mem

theorem ReturnTail.effect {base : Addr} {c : Invocation base} {s : CPU} (tail : ReturnTail c s) (status : s.reg 10#5 = 0#64) :
    ReturnBoundary c.cpu s (returned s) := by
  have slots : s.reg 2#5 + 576#64 = savedBase c.cpu := by
    rw [tail.stack, savedBase]
    bv_omega
  have link : s.mem.read64 (savedBase c.cpu) = c.cpu.reg 1#5 := by simpa using tail.saved ⟨0, by decide⟩
  have effect := wideLeave_effect s 576
  refine ⟨?_, ?_, ?_, ?_, effect.2.2.1⟩
  · change (execute (wideLeave 576) s).pc = _
    rw [effect.2.1]
    change s.mem.read64 (s.reg 2#5 + 576#64) &&& ~~~(1#64) = _
    rw [slots, link]
    exact align_link _ c.returnEven
  · change (execute (wideLeave 576) s).reg 2#5 = _
    rw [effect.1, tail.stack]
    exact BitVec.sub_add_cancel _ _
  · exact (Crypto.Ed25519.FePow.RISCV64.execute_keeps_register (wideLeave 576) s 10#5 (by decide +kernel)).trans status
  · intro i
    have list : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [list]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    change (execute (wideLeave 576) s).reg (frameSlot i.val).register = _
    rw [effect.2.2.2 _ present, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, slots]
    exact tail.saved i

private theorem returnDecode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < returnImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk returnImage m n := by
  have endAt : 152 + returnImage.length ≤ instructions.length := by decide +kernel
  have inWhole : 152 + n < instructions.length := by omega
  have agrees := wholeDecode m profile (152 + n) inWhole
  have chunk : returnImage[n]! = instructions[152 + n]! := by
    rw [getElem!_pos returnImage n bound, getElem!_pos instructions (152 + n) inWhole]
    exact List.getElem_drop
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

private theorem loadSlots (slots : List FrameSlot) (s : CPU) (locals : Nat)
    (supported : slots.all (fun slot => decide (slot.register ≠ 2#5)) = true) :
    dataEvents (slots.map (fun slot => Crypto.Poly1305.RISCV64.scalar
      (.load .double slot.register 2#5 (savedOffset locals slot)) 2)) s =
      slots.map (fun slot => Access.read (frameSlotAddress locals s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at supported
    let instruction := Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2
    change Access.read (frameSlotAddress locals s slot) .double :: dataEvents _ (instruction.step s) = _
    have stack : (instruction.step s).reg 2#5 = s.reg 2#5 := by
      apply instruction.keeps_register
      change some slot.register ≠ some (2#5 : Crypto.RISCV64.Reg)
      exact fun eq => supported.1 (Option.some.inj eq)
    rw [ih _ supported.2]
    simp only [List.map_cons, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro slot _
    rw [frameSlotAddress, stack]
    rfl

private theorem callerLeaveData (n : Nat) (s : CPU) :
    dataEvents (callerLeave n) s = frameSlots.map (fun slot =>
      Access.read (s.reg 2#5 + savedOffset n slot) .double) := by
  unfold callerLeave
  rw [dataEvents_append]
  have noData (u : CPU) : dataEvents
      [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (n + 112))) 2,
        Crypto.Poly1305.RISCV64.scalar .ret 2] u = [] := rfl
  rw [noData, List.append_nil, loadSlots _ _ _ (by decide +kernel)]
  rfl

private theorem return_placement {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 688) :
    SegmentAccess returnImage returnCode s (returned s) := by
  have split : instructions.take 152 ++ returnImage = instructions := List.take_append_drop _ _
  have grant (a : Access) (found : a ∈ dataEvents returnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change a ∈ dataEvents ((callerLeave 576).map wideFrameOp) s at found
    rw [Crypto.Ed25519.PublicKey.RISCV64.wideFrameEvents (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel),
      callerLeaveData] at found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp found
    have index := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot here)
    let word := stack.slice (576 + 8 * slot.index) 8 (by omega) (by omega) (by decide)
    refine ⟨?_, word.ram⟩
    change (((s.reg 2#5 + savedOffset 576 slot).toNat % 8 == 0) &&
      s.mem.canRead (s.reg 2#5 + savedOffset 576 slot) 8) = true
    rw [savedOffset, word.aligned, word.readable]
    rfl
  exact segmentFromLoadedText base (instructions.take 152) returnImage [] returnCode
    tail.pc (tail.pc.symm ▸ forwardEven base 442 (by have := c.aligned; omega) (by decide))
    (by rw [List.append_nil, split]; exact tail.text.loaded)
    502 tail.text.ram tail.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

theorem ReturnTail.path {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 688)
    (permissions : ScopedPermissions (borrow base c.cpu) s.mem) :
    BorrowedPhase (borrow base c.cpu).protected s (returned s) :=
  borrowedSegmentFromPermissions (return_placement tail stack) (by decide +kernel)
    (by decide +kernel) returnDecode permissions

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length borrowedSegment_observed)

theorem ReturnTail.counted {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 688)
    (permissions : ScopedPermissions (borrow base c.cpu) s.mem) :
    ∃ events, BorrowedSailTrace (borrow base c.cpu).protected s events (returned s) ∧ events.length = 15 ∧ events = (observePolyCode returnCode s) := by
  refine ⟨_, borrowedSegment_observed (return_placement tail stack)
    (by decide +kernel) (by decide +kernel) returnDecode permissions, ?_, rfl⟩
  rw [observePolyCode_length]
  rfl

end Crypto.Ed25519.PointAdd.RISCV64
