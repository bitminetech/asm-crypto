import Proofs.BlsG2InSubgroup.RISCVBoundary
import Proofs.BlsG2InSubgroup.RISCVFamily
import Proofs.HMACSHA256.RISCV64Frame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

def frame (s : CPU) : Region := ⟨s.reg 2-48#64,48⟩
def savedReg (i : Nat) := (frameSlot (if i = 0 then 0 else i+1)).register
def spill (s : CPU) :=
  writeWords s.mem (frame s).base (fun i => s.reg (savedReg i)) 5

def atIndex (base : Addr) (i : Nat) := base + BitVec.ofNat 64 (startOffset i)
theorem start_effect (s : CPU) :
    let t := execute start s
    t.reg 9 = s.reg 2 - 912#64 ∧ t.reg 18 = s.reg 10 ∧ t.reg 19 = s.reg 2 - 624#64 ∧ t.reg 20 = s.reg 11 ∧
    t.reg 2 = s.reg 2 - 624#64 ∧ t.mem = spill s ∧ t.pc = atIndex s.pc 0 := by
  simp (config := {decide := true}) [start,enter,saved,savePointers,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc,atIndex,startOffset,
    spill,frame,writeWords,savedReg,frameSlot,frameSlots,BitVec.sub_eq_add_neg] <;> rfl

theorem offset_eq : ∀ n : Site, BitVec.ofNat 64 (callOffset n) +
    BitVec.ofInt 64 (delta (op n).callee - callOffset n) = BitVec.ofInt 64 (delta (op n).callee) := by
  decide +kernel

structure Ready (base : Addr) (n : Site) (s t : CPU) : Prop where
  pc : t.pc = target base (op n).callee
  link : t.reg 1 = atIndex base (n.val+1)
  stack : t.reg 2 = if n.val = 1 then s.reg 2 - 288#64 else s.reg 2
  flag : t.reg 20 = s.reg 20
  bankEq : bank t = bank s
  memory : t.mem = s.mem
  args : Arguments (bank s) (t.reg 10) (t.reg 11) (t.reg 12) (op n)

theorem jumped {base : Addr} {n : Site} {s u : CPU} (pc : s.pc = atIndex base n.val)
    (h : Prepared n s u) : Ready base n s (execute [jump n] u) := by
  have atCall : u.pc = base + BitVec.ofNat 64 (callOffset n) := by
    rw [h.pc,pc,atIndex,BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_of_le (sites s n).2.2]
  have jumpRegs :
      let t := execute [jump n] u
      t.reg 1 = u.pc+4#64 ∧ t.reg 2 = u.reg 2 ∧ t.reg 9 = u.reg 9 ∧
      t.reg 18 = u.reg 18 ∧ t.reg 19 = u.reg 19 ∧ t.reg 20 = u.reg 20 ∧
      t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 ∧ t.reg 12 = u.reg 12 ∧ t.mem = u.mem := by
    simp (config := {decide := true}) [jump,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg]
  obtain ⟨link,sp,dst,src,work,flag,x,y,z,mem⟩ := jumpRegs
  refine ⟨?_,?_,sp.trans h.stack,flag.trans h.flag,?_,mem.trans h.memory,?_⟩
  · change u.pc + BitVec.ofInt 64 (delta (op n).callee-callOffset n) = _
    rw [atCall,BitVec.add_assoc,offset_eq,target]
  · rw [link,atCall,BitVec.add_assoc,atIndex,(sites s n).2.1,BitVec.ofNat_add]
  · simp only [bank,src,work,dst,h.src,h.work,h.dst]
  · rw [x,y,z];exact h.args

theorem block_effect {base : Addr} (n : Site) {s : CPU} (pc : s.pc = atIndex base n.val) :
    Ready base n s (execute (block n) s) := by
  unfold block execute
  rw [List.foldl_append]
  exact jumped pc (setup_effect n s)

#print axioms start_effect
#print axioms block_effect
end Crypto.BlsG2InSubgroup.RISCV64
