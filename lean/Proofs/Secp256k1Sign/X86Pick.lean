import Proofs.Secp256k1Sign.Pick
import Proofs.Secp256k1Sign.X86Reduction

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open ECDH.X86_64 (parentTrace observes combine)

set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

def flagTest : List Instr :=
  [⟨.setcc .ne (.reg .rax), 3⟩,
   ⟨.bin .and .b (.reg .rbp) (.reg .rax), 3⟩]

def qualify := combine ++ flagTest

def pick : List Instr :=
  [⟨.mov .d (.reg .rax) (.reg .r12), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.imm 1), 3⟩,
   ⟨.bin .and .d (.reg .rbp) (.reg .rax), 2⟩,
   ⟨.bin .or .d (.reg .r12) (.reg .rbp), 3⟩]

theorem pick_bytes (os) :
    span os 283 6 = qualify ∧ span os 346 10 = qualify ++ pick := by
  cases os <;> decide +kernel

private theorem flag_test (s : Cpu) (live : s.ms = none) (b : Bool) (flag : s.regs.get .rbp = bit64 b) :
    let t := runOps flagTest s
    t.regs.get .rbp = bit64 (b && !s.flags.zf) ∧ t.rip = s.rip + 6#64 ∧ t.mem = s.mem ∧
    (∀ r, r ≠ .rbp → r ≠ .rax → t.regs.get r = s.regs.get r) ∧ t.ms = none := by
  simp only [flagTest, runOps, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Cpu.undefBit, flag,
    Cc.eval, Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc]
  constructor
  · cases s.flags.zf <;> cases b <;> simp [bit64] <;> bv_kernel
  · intro r bp ax
    simp [Regs.get_set_ne, Ne.symm bp, Ne.symm ax]

structure Qualified (s t : Cpu) (b : Bool) : Prop where
  flag : t.regs.get .rbp = bit64 (b && nonzero (limbs s))
  words : limbs t = limbs s
  pc : t.rip = s.rip + 18#64
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rbp → r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem qualify_effect (s : Cpu) (live : s.ms = none) (b : Bool) (flag : s.regs.get .rbp = bit64 b) :
    Qualified s (runOps qualify s) b := by
  have a := ECDH.X86_64.combine_effect s live
  obtain ⟨f,p,m,r,l⟩ := flag_test _ a.live b ((a.regs _ (by decide)).trans flag)
  rw [qualify, execute_append]
  refine ⟨?_, ?_, ?_, m.trans a.memory, l, ?_⟩
  · rw [f, a.zero]; rfl
  · simp (config := {decide := true}) [limbs,r,a.regs]
  · rw [p,a.pc]; simp [BitVec.add_assoc]
  · intro i bp ax cx
    exact (r i bp ax).trans (a.regs i cx)

structure Picked (s t : Cpu) (old fresh : Bool) : Prop where
  take : t.regs.get .rbp = bit64 (fresh && !old)
  full : t.regs.get .r12 = bit64 (old || (fresh && !old))
  pc : t.rip = s.rip + 11#64
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rbp → r ≠ .rax → r ≠ .r12 → t.regs.get r = s.regs.get r

theorem pick_effect (s : Cpu) (live : s.ms = none) (old fresh : Bool)
    (full : s.regs.get .r12 = bit64 old) (usable : s.regs.get .rbp = bit64 fresh) :
    Picked s (runOps pick s) old fresh := by
  simp only [pick, runOps, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Cpu.undefBit, full, usable,
    Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc]
  refine ⟨?_,?_,rfl,rfl,rfl,?_⟩
  · cases old <;> cases fresh <;> simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,bit64]
  · cases old <;> cases fresh <;> simp (config := {decide := true}) [Regs.get_set_same,bit64]
  · intro r bp ax i
    simp [Regs.get_set_ne, Ne.symm bp, Ne.symm ax, Ne.symm i]

theorem pick_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace qualify s = parentTrace qualify t ∧
    parentTrace (qualify ++ pick) s = parentTrace (qualify ++ pick) t := by
  simp (config := {decide := true}) [qualify, combine, flagTest, pick, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveS,
    liveT, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, BitVec.add_assoc, pc]

end Crypto.Secp256k1.Sign.X86_64
