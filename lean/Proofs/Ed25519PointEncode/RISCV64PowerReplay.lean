import Proofs.Ed25519PointEncode.RISCV64Entry

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText
  BorrowedPhase borrowedSegmentFromPermissions forwardEven)
open Crypto.Keccak256 (byteLength)

private def retainPointers : List Op := [scalar (.add 8 0 11) 2, scalar (.add 9 0 10) 2]

theorem saved_effect (s : CPU) :
    (saved s).pc = s.pc + 32#64 ∧ (saved s).reg 2#5 = reservedStack s 96 ∧
      (saved s).reg 8#5 = s.reg 11#5 ∧ (saved s).reg 9#5 = s.reg 10#5 := by
  let frame := execute (callerEnter 96) s
  have shape : saved s = execute retainPointers frame := by
    unfold saved encodeEntryCode retainPointers frame
    rw [execute_append]
  have pc : (execute retainPointers frame).pc = frame.pc + 4#64 := by
    change frame.pc + 2#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have initial := caller_enter_execution s 96
  have gp (r : Reg) : frame.reg r = (s.put 2#5 (reservedStack s 96)).reg r :=
    by simp only [CPU.reg, show frame.regs = _ from initial.1]
  have pointers (t : CPU) :
      (execute retainPointers t).reg 2#5 = t.reg 2#5 ∧
      (execute retainPointers t).reg 8#5 = t.reg 11#5 ∧ (execute retainPointers t).reg 9#5 = t.reg 10#5 := by
    simp (config := {decide := true}) [execute, retainPointers, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.reg, CPU.advance, CPU.put]
  rw [shape]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pc, show frame.pc = s.pc + 28#64 from initial.2.1, BitVec.add_assoc]
    rfl
  · rw [(pointers frame).1, gp]
    simp
  · rw [(pointers frame).2.1, gp]
    simp
  · rw [(pointers frame).2.2, gp]
    simp

def powerEntry (s : CPU) := execute encodePowerCall (saved s)

structure PowerArguments (s out : CPU) : Prop where
  pc : out.pc = s.pc + 720#64
  link : out.reg 1#5 = s.pc + 18#64
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 8#5 = s.reg 8#5
  point : out.reg 9#5 = s.reg 9#5
  source : out.reg 10#5 = s.reg 9#5 + 64#64
  exponent : out.reg 11#5 = s.pc + 2168#64
  inverse : out.reg 12#5 = s.reg 2#5
  memory : out.mem = s.mem

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem powerArguments (s : CPU) : PowerArguments s (execute encodePowerCall s) := by
  constructor <;> simp (config := {decide := true}) [encodePowerCall, powerOffset, execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.advance, CPU.put, BitVec.add_assoc]

theorem powerDecode (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < encodePowerImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodePowerImage m n := by
  have inWhole : 16 + n < instructions.length := by
    have short : encodePowerImage.length = 5 := by decide +kernel
    have long : 21 ≤ instructions.length := by decide +kernel
    omega
  have member : 16 + n ∈ checkedEd25519PointEncodeStarts := by
    rw [← Option.some.inj ed25519pointencodeDecodeStartsComplete]
    exact List.mem_range.mpr inWhole
  have agrees := ed25519pointencodeDecodeAtStarts m profile (16 + n) member
  have chunk : encodePowerImage[n]! = instructions[16 + n]! := by
    rw [getElem!_pos encodePowerImage n bound, getElem!_pos instructions (16 + n) inWhole]
    change ((instructions.drop 16).take 5)[n] = instructions[16 + n]
    rw [List.getElem_take, List.getElem_drop]
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

set_option maxRecDepth 8192 in
theorem powerPlacement {base : Addr} (c : Invocation base) :
    SegmentAccess encodePowerImage encodePowerCall (saved c.cpu) (powerEntry c.cpu) := by
  have atSaved : (saved c.cpu).pc = base + 32#64 := by rw [(saved_effect c.cpu).1, c.entry]
  have stillText := c.text.segment (saved_placement c) (by decide +kernel) rfl
  have code : encodeEntryImage ++ encodePowerImage ++ encodeInstructions.drop 21 = encodeInstructions := by decide +kernel
  have empty (s : CPU) : dataEvents encodePowerCall s = [] := rfl
  exact segmentFromLoadedText base encodeEntryImage encodePowerImage (encodeInstructions.drop 21) encodePowerCall
    atSaved (atSaved.symm ▸ forwardEven base 32 c.even (by decide))
    (by rw [code]; exact stillText.loaded)
    158 stillText.ram stillText.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by simp [empty]) (by simp [empty])

theorem power_path {base : Addr} (c : Invocation base) :
    BorrowedPhase (borrow base c.cpu).protected c.cpu (powerEntry c.cpu) := by
  have prior := saved_path c
  have args := borrowedSegmentFromPermissions (powerPlacement c) (by decide +kernel) (by decide +kernel)
    powerDecode (c.permissions.preserved prior.permissions)
  exact prior.trans args

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length borrowedSegment_observed)

theorem power_counted {base : Addr} (c : Invocation base) :
    ∃ events, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events (powerEntry c.cpu) ∧
      events.length = 21 ∧ events = (observePolyCode encodeEntryCode c.cpu ++ observePolyCode encodePowerCall (saved c.cpu)) := by
  have prior := borrowedSegment_observed (saved_placement c) (by decide +kernel) (by decide +kernel)
    entryDecode c.permissions
  have args := borrowedSegment_observed (powerPlacement c) (by decide +kernel) (by decide +kernel)
    powerDecode (c.permissions.preserved prior.permissions)
  refine ⟨_, prior.append args, ?_, rfl⟩
  simp only [List.length_append, observePolyCode_length]
  rfl

end Crypto.Ed25519.PointEncode.RISCV64
