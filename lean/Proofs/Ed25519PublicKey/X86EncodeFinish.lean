import Proofs.Ed25519PublicKey.X86CopyResult
import Proofs.Ed25519PublicKey.PointEncoding

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)

def encodeXLimb (s : Cpu) := memoryWords s (s.regs.get .rsp + 32#64)
def encodeYLimb (s : Cpu) := memoryWords s (s.regs.get .rsp + 64#64)

def signCode := encodeFinishCode.take 5
def signStored (s : Cpu) := run signCode s

private def signXLoad : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32#64}), 5⟩
private def signShift : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩
private def signYLoad : Instr := stackCopyRead 88
private def signOr : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
private def signOutput : Instr := stackCopyWrite 24

private abbrev view (s : Cpu) := (s.regs, s.rip, s.mem, s.ms)

@[local simp] private theorem fullMask (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes

private theorem signXLoad_effect (s : Cpu) (live : s.ms = none) :
    step signXLoad s = {s with regs := s.regs.set .rcx (encodeXLimb s).low, rip := s.rip + 5#64} := by
  unfold signXLoad
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [encodeXLimb, memoryWords, Ea.addr, Ea.offset, Value.writeView_q]

private theorem signShift_effect (s : Cpu) (live : s.ms = none) :
    view (step signShift s) =
      (s.regs.set .rcx (s.regs.get .rcx <<< (63 : Nat)), s.rip + 4#64, s.mem, none) := by
  simp (config := {decide := true}) [view, signShift, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.shiftCount,
    Value.trunc, Value.writeView]

private theorem signYLoad_effect (s : Cpu) (live : s.ms = none) :
    step signYLoad s = {s with regs := s.regs.set .rax ((encodeYLimb s).high), rip := s.rip + 5#64} := by
  unfold signYLoad stackCopyRead
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [encodeYLimb, memoryWords, Ea.addr, Ea.offset, Value.writeView_q, BitVec.add_assoc]

private theorem signOr_effect (s : Cpu) (live : s.ms = none) :
    view (step signOr s) =
      (s.regs.set .rax (s.regs.get .rax ||| s.regs.get .rcx), s.rip + 3#64, s.mem, none) := by
  unfold signOr
  rw [step_or_reg_reg .q .rax .rcx live]
  simp [view, Cpu.getReg, Value.writeView_q, Value.trunc_q, live]

private theorem signOutput_effect (s : Cpu) (live : s.ms = none) :
    step signOutput s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbx + 24#64) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
  unfold signOutput stackCopyWrite
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.getReg]

structure SignStoreView (s out : Cpu) : Prop where
  mem : out.mem = s.mem.writeSize .q (s.regs.get .rbx + 24#64) (setSignBit (encodeXLimb s) (encodeYLimb s)).high
  stack : out.regs.get .rsp = s.regs.get .rsp
  target : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem signStored_effect (s : Cpu) (live : s.ms = none) : SignStoreView s (signStored s) := by
  let x := step signXLoad s
  let shifted := step signShift x
  let y := step signYLoad shifted
  let coded := step signOr y
  have a := signXLoad_effect s live
  have b := signShift_effect x ((congrArg Cpu.ms a).trans live)
  have c := signYLoad_effect shifted (congrArg (fun v => v.2.2.2) b)
  have d := signOr_effect y ((congrArg Cpu.ms c).trans (congrArg (fun v => v.2.2.2) b))
  have store := signOutput_effect coded (congrArg (fun v => v.2.2.2) d)
  have shiftedRegs : shifted.regs = _ := congrArg Prod.fst b
  have shiftedMem : shifted.mem = x.mem := congrArg (fun v => v.2.2.1) b
  have codedRegs : coded.regs = _ := congrArg Prod.fst d
  have codedMem : coded.mem = y.mem := congrArg (fun v => v.2.2.1) d
  have codedLive : coded.ms = none := congrArg (fun v => v.2.2.2) d
  change SignStoreView s (step signOutput coded)
  rw [store]
  constructor <;> simp (config := {decide := true}) [codedRegs, codedMem, codedLive, show y = _ from c,
    shiftedRegs, shiftedMem, show x = _ from a, setSignBit, encodeXLimb, encodeYLimb, memoryWords,
    Regs.get_set_ne, Regs.get_set_same]

theorem signStored_pc (s : Cpu) (live : s.ms = none) : (signStored s).rip = s.rip + 21#64 := by
  let x := step signXLoad s
  let shifted := step signShift x
  let y := step signYLoad shifted
  let coded := step signOr y
  have a := signXLoad_effect s live
  have b := signShift_effect x ((congrArg Cpu.ms a).trans live)
  have c := signYLoad_effect shifted (congrArg (fun v => v.2.2.2) b)
  have d := signOr_effect y ((congrArg Cpu.ms c).trans (congrArg (fun v => v.2.2.2) b))
  have stored := signOutput_effect coded (congrArg (fun v => v.2.2.2) d)
  change (step signOutput coded).rip = _
  rw [show (step signOutput coded).rip = _ from congrArg Cpu.rip stored,
    show coded.rip = _ from congrArg (fun v => v.2.1) d,
    show y.rip = _ from congrArg Cpu.rip c, show shifted.rip = _ from congrArg (fun v => v.2.1) b,
    show x.rip = _ from congrArg Cpu.rip a]
  simp only [BitVec.add_assoc]
  rfl

structure EncodeFinishAccess (s : Cpu) : Prop where
  live : s.ms = none
  copy : ReadingCopy (signStored s) 64 3
  source : ∀ i : Fin 3, ∀ j : Fin 8,
    8 ≤ (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (s.regs.get .rbx + 24#64)).toNat

private theorem signStore_copyWord (s : Cpu) (access : EncodeFinishAccess s) (i : Fin 3) :
    stackCopyValue (signStored s) 64 i.val = stackCopyValue s 64 i.val := by
  have store := signStored_effect s access.live
  unfold stackCopyValue stackCopySource
  rw [store.stack, byteView_read64, byteView_read64, store.mem, byteView_write64]
  apply read64_eq_of_cells
  intro j
  simpa [Crypto.HMACSHA256.ARM64.writeWords] using writeWords_outside (byteView s.mem) (s.regs.get .rbx + 24#64)
    (fun _ => (setSignBit (encodeXLimb s) (encodeYLimb s)).high) 1 _ (access.source i j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeFinish_words (s : Cpu) (access : EncodeFinishAccess s) :
    memoryWords (run encodeFinishCode s) (s.regs.get .rbx) = setSignBit (encodeXLimb s) (encodeYLimb s) := by
  let before := signStored s
  let out := stackCopyPrefix before 64 3
  have shape : run encodeFinishCode s = out := by
    unfold out before signStored
    rw [show encodeFinishCode = signCode ++ stackCopyWord 64 0 ++ stackCopyWord 64 1 ++ stackCopyWord 64 2 from rfl]
    rfl
  have stored := signStored_effect s access.live
  have copied := stackCopyPrefix_effect before 64 3 stored.live access.copy 3 (by decide)
  have target : stackCopyTarget before = s.regs.get .rbx := stored.target
  have word (i : Fin 3) :
      out.mem.readSize .q (s.regs.get .rbx + BitVec.ofNat 64 (8 * i.val)) = stackCopyValue s 64 i.val := by
    rw [byteView_read64, show byteView out.mem = _ from copied.mem, ← target,
      writeWords_word _ _ _ 3 i.val i.isLt (by decide)]
    exact signStore_copyWord s access i
  have a : out.mem.readSize .q (s.regs.get .rbx) = (encodeYLimb s).low := by
    simpa [stackCopyValue, stackCopySource, encodeYLimb, memoryWords] using word 0
  have b : out.mem.readSize .q (s.regs.get .rbx + 8#64) = (encodeYLimb s).midLow := word 1
  have c : out.mem.readSize .q (s.regs.get .rbx + 16#64) = (encodeYLimb s).midHigh := word 2
  have d : out.mem.readSize .q (s.regs.get .rbx + 24#64) = (setSignBit (encodeXLimb s) (encodeYLimb s)).high := by
    have beforeWord : before.mem.readSize .q (s.regs.get .rbx + 24#64) =
        (setSignBit (encodeXLimb s) (encodeYLimb s)).high := by
      rw [show before.mem = _ from stored.mem]
      exact read64_write64 _ _ _
    rw [byteView_read64, show byteView out.mem = _ from copied.mem, target, ← beforeWord, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply writeWords_outside
    have offset : s.regs.get .rbx + 24#64 + BitVec.ofNat 64 j.val - s.regs.get .rbx =
        24#64 + BitVec.ofNat 64 j.val := by
      rw [BitVec.add_assoc, BitVec.add_comm (s.regs.get .rbx), BitVec.add_sub_cancel]
    rw [offset]
    exact (show ∀ k : Fin 8, 24 ≤ (24#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
  rw [shape]
  change ⟨out.mem.readSize .q (s.regs.get .rbx), out.mem.readSize .q (s.regs.get .rbx + 8#64),
    out.mem.readSize .q (s.regs.get .rbx + 16#64), out.mem.readSize .q (s.regs.get .rbx + 24#64)⟩ =
    setSignBit (encodeXLimb s) (encodeYLimb s)
  rw [a, b, c, d]
  rfl

end Crypto.Ed25519.PublicKey.X86_64
