import Proofs.Secp256k1Sign.X86Pick
import Proofs.Secp256k1Sign.Copy

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Copy (dest source offset word written iterate)
open ECDH.X86_64 (parentTrace trace_append observes)

set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

def copyStart : List Instr := [⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]
def indexed (off : Val) : Ea := {base := some .rsp, index := some .rcx, scale := .s1, disp := off}

def copyBody : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (indexed 128)), 8⟩,
   ⟨.mov .q (.reg .rdx) (.mem (indexed 712)), 8⟩,
   ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩,
   ⟨.cmov .ne .q .rax (.reg .rdx), 4⟩,
   ⟨.mov .q (.mem (indexed 128)) (.reg .rax), 8⟩]

def copyCount : List Instr :=
  [⟨.bin .add .d (.reg .rcx) (.imm 8), 3⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 64), 3⟩]

def copyJump : Instr := ⟨.jcc .ne (-38#64), 2⟩
def copyCode := copyBody ++ copyCount ++ [copyJump]

theorem copy_bytes (os) : span os 356 1 = copyStart ∧ span os 357 8 = copyCode := by
  cases os <;> decide +kernel

structure Copied (s t : Cpu) (b : Bool) (i : Nat) : Prop where
  memory : byteView t.mem = (byteView s.mem).write64 (dest (s.regs.get .rsp) i)
    (word (byteView s.mem) (s.regs.get .rsp) b i)
  pc : t.rip = s.rip + 30#64
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem copy_body (s : Cpu) (i : Nat) (b : Bool) (live : s.ms = none)
    (cursor : s.regs.get .rcx = offset i) (mask : s.regs.get .rbp = bit64 b) :
    Copied s (runOps copyBody s) b i := by
  simp only [copyBody,runOps,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Cpu.undefBit, mask, cursor,
    Cc.eval, Value.writeView_q, BitVec.add_assoc, Ea.addr, Ea.offset, indexed, Scale.toVal, Cpu.readMem,
    Cpu.writeMem, Flags.logic, Flags.fromResult, Value.isZero]
  refine ⟨?_,rfl,rfl,?_⟩
  · cases b <;> simp (config := {decide := true}) [byteView_write64,byteView_read64,word,dest,source,
      BitVec.add_assoc,BitVec.add_comm (offset i)]
  · intro r a d
    simp [Regs.get_set_ne, Ne.symm a, Ne.symm d]

private theorem increment (i : Fin 8) :
    Value.writeView .d (offset i.val) (Flags.addResult .d (Value.trunc .d (offset i.val)) (Value.trunc .d 8#64)) =
      offset (i.val + 1) := by revert i; decide +kernel

private theorem condition (i : Fin 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (Value.trunc .d (offset (i.val + 1))) (Value.trunc .d 64#64) f) =
      decide (i.val+1 < 8) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult]
  revert i
  decide +kernel

theorem copy_counter (s : Cpu) (i : Fin 8) (live : s.ms = none) (cursor : s.regs.get .rcx = offset i.val) :
    let t := runOps copyCount s
    t.rip = s.rip + 6#64 ∧ t.ms = none ∧ t.regs = s.regs.set .rcx (offset (i.val + 1)) ∧
      t.mem = s.mem ∧ Cc.ne.eval t.flags = decide (i.val + 1 < 8) := by
  simp only [copyCount,runOps,List.foldl_cons,List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get_set_same, cursor, BitVec.add_assoc,
    increment,condition]

structure CopyStep (s t : Cpu) (b : Bool) (i : Nat) : Prop where
  memory : byteView t.mem = (byteView s.mem).write64 (dest (s.regs.get .rsp) i)
    (word (byteView s.mem) (s.regs.get .rsp) b i)
  cursor : t.regs.get .rcx = offset (i+1)
  pc : t.rip = s.rip + if i+1 < 8 then 0#64 else 38#64
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem copy_step (s : Cpu) (i : Nat) (hi : i < 8) (b : Bool) (live : s.ms = none)
    (cursor : s.regs.get .rcx = offset i) (mask : s.regs.get .rbp = bit64 b)
    (target : canonical s.rip = true) : CopyStep s (runOps copyCode s) b i := by
  let u := runOps copyBody s
  let t := runOps copyCount u
  have h : Copied s u b i := copy_body s i b live cursor mask
  obtain ⟨pc,l,r,m,z⟩ := copy_counter u ⟨i,hi⟩ h.live ((h.saved _ (by decide) (by decide)).trans cursor)
  have p : t.rip = s.rip + 36#64 := by rw [pc,h.pc]; simp [BitVec.add_assoc]
  have back : t.rip + 2#64 + (-38#64) = s.rip := by rw [p]; bv_omega
  rw [copyCode,execute_append,execute_append]
  change CopyStep s (X86.step copyJump t) b i
  rw [copyJump,step_jcc _ _ (show t.ms = none from l) (by intro _; rwa [back])]
  refine ⟨?_,?_,?_,l,?_⟩
  · change byteView t.mem = _
    rw [show t.mem = u.mem from m,h.memory]
  · change t.regs.get .rcx = _
    rw [show t.regs = _ from r,Regs.get_set_same]
  · change Cc.ne.eval t.flags = decide (i+1 < 8) at z
    simp [z,p,BitVec.add_assoc]
    split <;> simp
  · intro j a d c
    change t.regs.get j = _
    rw [show t.regs = _ from r,Regs.get_set_ne _ _ _ _ c.symm,h.saved j a d]

theorem copy_step_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (cursor : s.regs.get .rcx = t.regs.get .rcx) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace copyCode s = parentTrace copyCode t := by
  simp (config := {decide := true}) [copyCode,copyBody,copyCount,copyJump,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,liveS,liveT,
    Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,BitVec.add_assoc,pc,stack,cursor,
    indexed,Ea.addr,Ea.offset,Regs.get_set_ne,Cpu.writeMem]

end Crypto.Secp256k1.Sign.X86_64
