import Proofs.AES128CTR.X86Fragments
import Proofs.ChaCha20.X86XorStep
import Proofs.Poly1305.X86BlocksAccess
import X86.Theorems

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (CopyWidth execute fromReg)
open Crypto.Keccak256 (byteLength decodeSequence)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.X86_64 (dataAccesses operandAccess)

def copySource (s : Cpu) : Val := s.regs.get .rbp
def copyTarget (s : Cpu) : Val := s.regs.get .r12
def copyStream (s : Cpu) : Val := s.regs.get .rsp + s.regs.get .rdx

private def selector : Operand := .mem {base := some .rsp, index := some .rdx}
private def sourceOperand : Operand := .mem (fromReg .rbp 0)
private def targetOperand : Operand := .mem (fromReg .r12 0)

def copyLoad : CopyWidth → Instr
  | .word => ⟨.mov .q (.reg .rax) sourceOperand, 4⟩
  | .byte => ⟨.movx .zero .d .b .rax sourceOperand, 4⟩

private def copyXor (w : CopyWidth) : Instr :=
  ⟨.bin .xor w.size (.reg .rax) selector, if w = .word then 4 else 3⟩

private def copyStore (w : CopyWidth) : Instr := ⟨.mov w.size targetOperand (.reg .rax), 4⟩

def copyInstructions (w : CopyWidth) : List Instr := [copyLoad w, copyXor w, copyStore w]

theorem copy_load_frame (w : CopyWidth) (s : Cpu) (live : s.ms = none) :
    let out := step (copyLoad w) s
    out.ms = none ∧ ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r := by
  cases w with
  | word =>
    change let out := step ⟨.mov .q (.reg .rax) (.mem (fromReg .rbp 0)), 4⟩ s
      out.ms = none ∧ ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r
    rw [step_mov_reg_mem .q .rax _ live rfl]
    exact ⟨live, fun r different => Regs.get_set_ne _ _ _ _ different.symm⟩
  | byte =>
    change let out := step ⟨.movx .zero .d .b .rax (.mem (fromReg .rbp 0)), 4⟩ s
      out.ms = none ∧ ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r
    rw [step_movx_memsrc .zero .d .b .rax _ live rfl]
    exact ⟨live, fun r different => Regs.get_set_ne _ _ _ _ different.symm⟩

set_option maxRecDepth 8192 in
theorem copy_body_data (a : Authority) (w : CopyWidth) (s : Cpu) (live : s.ms = none)
    (source : DataPermitted a ⟨false, copySource s, w.bytes⟩)
    (stream : DataPermitted a ⟨false, copyStream s, w.bytes⟩)
    (target : DataPermitted a ⟨true, copyTarget s, w.bytes⟩) :
    DataGrants a (copyInstructions w) s := by
  have member (e : DataAccess) (allowed : DataPermitted a e) (access : DataAccess) (hit : access ∈ [e]) :
      DataPermitted a access := by rw [List.mem_singleton.mp hit]; exact allowed
  let loaded := step (copyLoad w) s
  obtain ⟨x86Alive, frame⟩ := copy_load_frame w s live
  have kept (r : GPR) (neq : r ≠ .rax) : loaded.regs.get r = s.regs.get r := frame r neq
  refine ⟨⟨_, ?_, member _ source⟩, ⟨_, ?_, member _ stream⟩, ⟨_, ?_, member _ target⟩, True.intro⟩
  · cases w <;> simp [copyLoad, sourceOperand, copySource, CopyWidth.bytes, Size.bytes,
      ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromReg]
  · change ctrAccesses loaded (copyXor w) = _
    cases w <;> simp (config := {decide := true}) [copyXor, selector, copyStream, CopyWidth.size, CopyWidth.bytes, Size.bytes,
      ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Scale.toVal, kept]
  · have afterXor : (step (copyXor w) loaded).regs.get .r12 = s.regs.get .r12 := by
      change (step ⟨.bin .xor w.size (.reg .rax) selector, if w = .word then 4 else 3⟩ loaded).regs.get .r12 = _
      rw [step_xor_reg_op w.size .rax false selector x86Alive rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
      exact kept .r12 (by decide)
    change ctrAccesses (step (copyXor w) loaded) (copyStore w) = _
    cases w <;> simp [copyStore, targetOperand, copyTarget, CopyWidth.size, CopyWidth.bytes, Size.bytes,
      ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromReg, afterXor]

private def ctrXorDecoded :=
  decodeSequence decodeChunk Instr.len (byteLength ctrXorInstructions) 0 ctrXorInstructions

private def fragment (start stop : Nat) (code : List Instr) : Prop :=
  (ctrXorDecoded.map fun entries => (entries.filter fun p => start ≤ p.1 && p.1 < stop).map Prod.snd) = some code

set_option maxRecDepth 8192 in
theorem copy_bound :
    fragment 0x99 0xa5 (copyInstructions .word) ∧ fragment 0xc0 0xcb (copyInstructions .byte) := by
  unfold fragment
  decide +kernel

def copyMemory (w : CopyWidth) (s : Cpu) : Mem :=
  s.mem.writeSize w.size (copyTarget s)
    (Value.trunc w.size (s.mem.readSize w.size (copySource s) ^^^ s.mem.readSize w.size (copyStream s)))

private theorem byte_copy_value (old source stream : Val) :
    Value.trunc .b (Value.trunc .b (Value.writeView .d old (Value.zext .b source)) ^^^ stream) =
      Value.trunc .b (source ^^^ stream) := by
  simp only [Value.trunc, Value.writeView, Value.zext, Size.mask]
  bv_kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem copy_effect (w : CopyWidth) (s : Cpu) (live : s.ms = none) :
    let out := execute (copyInstructions w) s
    out.mem = copyMemory w s ∧ out.ms = none ∧ out.rip = s.rip + (if w = .word then 12#64 else 11#64) ∧
      copySource out = copySource s ∧ copyTarget out = copyTarget s ∧ copyStream out = copyStream s ∧
      out.regs.get .rcx = s.regs.get .rcx ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) := by
  let ea : Ea := {base := some .rsp, index := some .rdx}
  cases w with
  | word =>
    have shape : execute (copyInstructions .word) s = step ⟨.mov .q (.mem (fromReg .r12 0)) (.reg .rax), 4⟩
      (step ⟨.bin .xor .q (.reg .rax) (.mem ea), 4⟩ (step ⟨.mov .q (.reg .rax) (.mem (fromReg .rbp 0)), 4⟩ s)) := rfl
    rw [shape]
    rw [step_mov_reg_mem .q .rax _ live rfl, step_xor_reg_op .q .rax false (.mem ea) (by exact live) rfl,
      step_mov_mem_reg .q _ .rax (by exact live) rfl]
    simp (config := {decide := true}) [copyMemory, copySource, copyTarget, copyStream, CopyWidth.size, ea,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, fromReg, Value.writeView,
      live, BitVec.add_assoc]
    intro r keep
    simp [Regs.get_set_ne, Ne.symm keep]
  | byte =>
    have shape : execute (copyInstructions .byte) s = step ⟨.mov .b (.mem (fromReg .r12 0)) (.reg .rax), 4⟩
      (step ⟨.bin .xor .b (.reg .rax) (.mem ea), 3⟩ (step ⟨.movx .zero .d .b .rax (.mem (fromReg .rbp 0)), 4⟩ s)) := rfl
    rw [shape]
    rw [step_movx_memsrc .zero .d .b .rax _ live rfl, step_xor_reg_op .b .rax false (.mem ea) (by exact live) rfl,
      step_mov_mem_reg .b _ .rax (by exact live) rfl]
    simp (config := {decide := true}) [copyMemory, copySource, copyTarget, copyStream, CopyWidth.size, ea,
      Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, fromReg, byte_copy_value,
      live, BitVec.add_assoc]
    intro r keep
    simp [Regs.get_set_ne, Ne.symm keep]

private theorem read_byte (m : Mem) (a : Val) : m.readSize .b a = ((Crypto.X86_64.byteView m).read8 a).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, Crypto.X86_64.byteView_read]

private theorem byte_xor_value (a b : BitVec 8) :
    (Value.trunc .b (a.setWidth 64 ^^^ b.setWidth 64)).setWidth 8 = a ^^^ b := by
  simp only [Value.trunc, Size.mask]
  bv_kernel

theorem copy_memory_writes (w : CopyWidth) (s : Cpu) :
    Crypto.ChaCha20.XorWrites (copySource s) (copyStream s) (copyTarget s) w.bytes
      (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (copyMemory w s)) := by
  cases w
  · have effect : Crypto.X86_64.byteView (copyMemory .word s) =
        Crypto.ChaCha20.xorWord (Crypto.X86_64.byteView s.mem) (copySource s) (copyStream s) (copyTarget s) := by
      simp [copyMemory, CopyWidth.size, Value.trunc_q, Crypto.ChaCha20.xorWord,
        Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_write64]
    rw [effect]
    exact Crypto.ChaCha20.singleWordWrites _ _ _ _
  · have effect : Crypto.X86_64.byteView (copyMemory .byte s) =
        Crypto.ChaCha20.xorByte (Crypto.X86_64.byteView s.mem) (copySource s) (copyStream s) (copyTarget s) := by
      simp [copyMemory, CopyWidth.size, Crypto.ChaCha20.xorByte, read_byte, Mem.writeSize, Mem.writeN,
        Size.bytes, Crypto.X86_64.byteView_write, byte_xor_value]
    rw [effect]
    exact Crypto.ChaCha20.singleByteWrites _ _ _ _

end Crypto.AES128CTR.X86_64
