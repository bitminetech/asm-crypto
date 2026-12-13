import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.X86Initialize
import Proofs.ChaCha20.XorMemory
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write byteView_read64 byteView_write64)

def move (dst src : GPR) (width : Size := .q) : Instr :=
  ⟨.mov width (.reg dst) (.reg src), 3⟩

def xorPrefix : List Instr :=
  [⟨.mov .d (.reg .rdx) (.mem {base := some .rdx}), 2⟩,
   ⟨.mov .q (.reg .r10) (.mem {base := some .r8}), 3⟩,
   move .r8 .r9, move .r9 .r10]

def xorBodyOffset : Nat := xorOffset + 11

def inputSetup : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx .d, move .r13 .rcx, move .r14 .r8, move .r15 .r9]

def xorEnter : List Instr := Crypto.HMACSHA256.X86_64.saveCode .entry ++ inputSetup

def xorSuccess : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def xorReturn : List Instr := xorSuccess :: Crypto.HMACSHA256.X86_64.returnCode 72#64 4

def inputGuard : List Instr :=
  [⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩, ⟨.jcc .e 95#64, 2⟩]

def counterSlot : Ea := {base := some .rsp, disp := 64#64}
def saveCounter : Instr := ⟨.mov .d (.mem counterSlot) (.reg .r12), 5⟩
def forwardCounter : Instr := ⟨.lea .q .rsi counterSlot, 5⟩

def blockArguments : List Instr :=
  [move .rdi .rbx, saveCounter, forwardCounter, move .rdx .rbp, move .rcx .rsp]

def localBlockCall : Instr := ⟨.call (.rel (-456#64)), 5⟩

def selectChunk : List Instr :=
  [⟨.un .inc .d (.reg .r12), 3⟩, ⟨.bin .cmp .q (.reg .r15) (.imm 64#64), 4⟩, ⟨.jcc .b 39#64, 2⟩]

def startIndex : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩

private def indexed (r : GPR) : Operand := .mem {base := some r, index := some .rcx}

inductive CopyWidth where
  | word
  | byte
  deriving DecidableEq

def CopyWidth.bytes : CopyWidth → Nat
  | .word => 8
  | .byte => 1

def CopyWidth.size : CopyWidth → Size
  | .word => .q
  | .byte => .b

def CopyWidth.load : CopyWidth → Instr
  | .word => ⟨.mov .q (.reg .rax) (indexed .r13), 5⟩
  | .byte => ⟨.movx .zero .d .b .rax (indexed .r13), 6⟩

def CopyWidth.mix (w : CopyWidth) : Instr :=
  ⟨.bin .xor w.size (.reg .rax) (indexed .rsp), if w = .word then 4 else 3⟩

def CopyWidth.save (w : CopyWidth) : Instr :=
  ⟨.mov w.size (indexed .r14) (.reg .rax), 4⟩

def CopyWidth.copy (w : CopyWidth) : List Instr := [w.load, w.mix, w.save]

def CopyWidth.control : CopyWidth → List Instr
  | .word =>
    [⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩,
     ⟨.bin .cmp .q (.reg .rcx) (.imm 64#64), 4⟩, ⟨.jcc .b (-23#64), 2⟩]
  | .byte =>
    [⟨.un .inc .q (.reg .rcx), 3⟩,
     ⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩, ⟨.jcc .b (-21#64), 2⟩]

def advanceStream : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 64#64), 4⟩,
   ⟨.bin .add .q (.reg .r14) (.imm 64#64), 4⟩,
   ⟨.bin .sub .q (.reg .r15) (.imm 64#64), 4⟩, ⟨.jmp (.rel (-77#64)), 2⟩]

private def bytesAt (start stop : Nat) (code : List Instr) : Prop :=
  (xorCode.map fun sites => (sites.filter fun (off, _) => start + 11 ≤ off && off < stop + 11).map Prod.snd) = some code

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem xor_fragments :
    bytesAt 0 0x20 xorEnter ∧ bytesAt 0x20 0x25 inputGuard ∧
    bytesAt 0x25 0x3d (blockArguments ++ [localBlockCall]) ∧ bytesAt 0x3d 0x46 selectChunk ∧
    bytesAt 0x46 0x48 [startIndex] ∧ bytesAt 0x48 0x5f (CopyWidth.word.copy ++ CopyWidth.word.control) ∧
    bytesAt 0x5f 0x6d advanceStream ∧ bytesAt 0x6d 0x6f [startIndex] ∧
    bytesAt 0x6f 0x84 (CopyWidth.byte.copy ++ CopyWidth.byte.control) ∧ bytesAt 0x84 0x95 xorReturn := by
  unfold bytesAt
  decide +kernel

def source (s : Cpu) : Val := s.regs.get .r13 + s.regs.get .rcx
def target (s : Cpu) : Val := s.regs.get .r14 + s.regs.get .rcx
def scratch (s : Cpu) : Val := s.regs.get .rsp + s.regs.get .rcx

def CopyWidth.memory (w : CopyWidth) (s : Cpu) : Arm64.Memory :=
  match w with
  | .word => xorWord (byteView s.mem) (source s) (scratch s) (target s)
  | .byte => xorByte (byteView s.mem) (source s) (scratch s) (target s)

private theorem read_byte (m : Mem) (a : Val) : m.readSize .b a = ((byteView m).read8 a).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, Crypto.X86_64.byteView_read]

private theorem trunc_q (v : Val) : Value.trunc .q v = v := by
  exact Crypto.HMACSHA256.X86_64.q_trunc _

private theorem trunc_byte (v : Val) : Value.trunc .b v = (v.setWidth 8).setWidth 64 := by
  simp only [Value.trunc, Size.mask, Size.bits]
  bv_kernel

private theorem low_xor (a b : Val) : (a ^^^ b).setWidth 8 = a.setWidth 8 ^^^ b.setWidth 8 := by
  bv_kernel

private theorem low_extend (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v := by
  bv_kernel

private theorem write_low (v old : Val) :
    (Value.writeView .b old v).setWidth 8 = v.setWidth 8 := by
  simp only [Value.writeView, Size.mask, Size.bits, Value.trunc]
  bv_kernel

def loadedSlice (w : CopyWidth) (s : Cpu) : Cpu :=
  let v := s.mem.readSize w.size (source s)
  {s with
    regs := s.regs.set .rax v
    rip := s.rip + BitVec.ofNat 64 w.load.len}

theorem load_slice (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    step w.load s = loadedSlice w s := by
  have mask (b : BitVec 8) : b.setWidth 64 &&& 255#64 &&& 4294967295#64 = b.setWidth 64 := by
    bv_kernel
  cases w <;>
    simp (config := { decide := true }) [CopyWidth.load, CopyWidth.size, loadedSlice, step,
      live, indexed, Ea.addr, Ea.offset, Scale.toVal, source, trunc_q,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeOperand,
      Value.zext, Op.lockIllegal, wellFormed2, Operand.isMem, trunc_byte, read_byte, low_extend,
      Value.writeView, Value.trunc, Size.mask, Size.bits, mask]

def mixedSlice (w : CopyWidth) (s : Cpu) : Cpu :=
  let result := Value.trunc w.size (s.regs.get .rax ^^^ s.mem.readSize w.size (scratch s))
  let (af, out) := s.undefBit
  {out with
    regs := s.regs.set .rax (Value.writeView w.size (s.regs.get .rax) result)
    flags := Flags.logic w.size result af s.flags
    rip := s.rip + BitVec.ofNat 64 w.mix.len}

theorem mix_slice (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    step w.mix s = mixedSlice w s := by
  cases w <;>
    simp (config := { decide := true }) [CopyWidth.mix, CopyWidth.size, mixedSlice, step,
      live, indexed, Ea.addr, Ea.offset, Scale.toVal, scratch, trunc_q,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeOperand,
      Cpu.setFlags, Op.lockIllegal, wellFormed2, Operand.isMem, trunc_byte, read_byte, low_extend,
      low_xor]

def savedSlice (w : CopyWidth) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize w.size (target s) (s.regs.get .rax)
    rip := s.rip + 4#64}

theorem save_slice (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    step w.save s = savedSlice w s := by
  cases w <;>
    simp (config := { decide := true }) [CopyWidth.save, CopyWidth.size, savedSlice, step,
      live, indexed, Ea.addr, Ea.offset, Scale.toVal, target, trunc_q, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.writeOperand, Cpu.writeMem, wellFormed2, Operand.isMem,
      trunc_byte, Mem.writeSize, Mem.writeN, Size.bytes, low_extend]
  all_goals bv_kernel

set_option maxHeartbeats 4800000 in
theorem copy_step (w : CopyWidth) (s : Cpu) (live : s.stopped = false) :
    let t := execute w.copy s
    byteView t.mem = w.memory s ∧ t.rip = s.rip + 13#64 ∧ t.stopped = false ∧
    ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r := by
  let loaded := loadedSlice w s
  let mixed := mixedSlice w loaded
  let out := savedSlice w mixed
  have firstLive : loaded.stopped = false := live
  have nextLive : mixed.stopped = false := live
  have split : execute w.copy s = out := by
    change step w.save (step w.mix (step w.load s)) = _
    rw [load_slice w s live, mix_slice w loaded firstLive, save_slice w mixed nextLive]
  rw [split]
  have regs (r : GPR) (other : r ≠ .rax) : mixed.regs.get r = s.regs.get r := by
    simp [mixed, loaded, mixedSlice, loadedSlice, Regs.get_set_ne _ _ _ _ other.symm]
  have ks : scratch loaded = scratch s := by
    simp (config := { decide := true }) [loaded, loadedSlice, scratch]
  have dst : target mixed = target s := by
    simp only [target, regs .r14 (by decide), regs .rcx (by decide)]
  refine ⟨?_, ?_, nextLive, regs⟩
  · change byteView (mixed.mem.writeSize w.size (target mixed) (mixed.regs.get .rax)) = _
    rw [dst]
    have mem : mixed.mem = s.mem := rfl
    rw [mem]
    have val : mixed.regs.get .rax = Value.writeView w.size (s.mem.readSize w.size (source s))
        (Value.trunc w.size (s.mem.readSize w.size (source s) ^^^ s.mem.readSize w.size (scratch s))) := by
      change Value.writeView w.size _ _ = _
      rw [ks]
      simp [loaded, loadedSlice]
    rw [val]
    cases w
    · simp [CopyWidth.size, CopyWidth.memory, byteView_write64, byteView_read64, xorWord, trunc_q]
    · simp [CopyWidth.size, CopyWidth.memory, xorByte, Mem.writeSize, Mem.writeN,
        byteView_write, Size.bytes, write_low, trunc_byte, read_byte, low_xor, low_extend]
  · cases w <;> simp [out, mixed, loaded, savedSlice, mixedSlice, loadedSlice, CopyWidth.load,
      CopyWidth.mix, BitVec.add_assoc]

end Crypto.ChaCha20.X86_64
