import Proofs.BlsG2InSubgroup.RISCVCollect
import Proofs.BlsG2InSubgroup.Flag
import Proofs.BlsG2InSubgroup.RISCVFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.X25519.Invert.RISCV64 (observations_append dataGrants_append)

def storeEvents (pc dst : Addr) : Trace :=
  [[.fetch pc 4],[.fetch (pc+4#64) 4,.write dst .double],[.fetch (pc+8#64) 2]]

structure Stored (s t : CPU) (w pc : Addr) : Prop where
  pcEq : t.pc = pc
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem.write64 (s.reg 20) w
  status : t.reg 10 = 0#64
  kept : Untouched s t

theorem store_effect (s : CPU) :
    Stored s (execute storeFlag s) (bit (s.reg 5 == 0#64)) (s.pc+10#64) ∧
    observations storeFlag s = storeEvents s.pc (s.reg 20) := by
  constructor
  · constructor
    case kept =>
      intro i hi
      fin_cases i <;> simp (config := {decide := true}) [storeFlag,frameSlot,frameSlots,execute,Op.step,
        scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg] at hi ⊢
    all_goals
      simp (config := {decide := true}) [storeFlag,bit,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
        Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc,
        Crypto.RISCV64.Width.store] <;> rfl
  · simp (config := {decide := true}) [storeEvents,storeFlag,observations,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc]

theorem store_data (s : CPU) (wr : (Access.write (s.reg 20) .double).permitted s.mem = true) :
    DataGrants storeFlag s := by
  refine ⟨rfl,?_,rfl,trivial⟩
  simp (config := {decide := true}) [storeEvents,storeFlag,observations,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc] at wr ⊢
  exact wr

def output := collect ++ storeFlag
def outputEvents (pc pt dst : Addr) := scanEvents pc pt 12 ++ storeEvents (pc+98#64) dst

theorem output_effect (s : CPU) :
    Stored s (execute output s) (bit (aggregate s.mem (s.reg 9) == 0#64)) (s.pc+108#64) ∧
    observations output s = outputEvents s.pc (s.reg 9) (s.reg 20) := by
  obtain ⟨b,tr⟩ := scan_effect s 12
  obtain ⟨c,ev⟩ := store_effect (execute (scan 12) s)
  have pc : position s.pc 12 = s.pc+98#64 := by simp [position,BitVec.add_assoc]
  rw [show output = scan 12 ++ storeFlag from rfl,run_append,observations_append,
    tr,ev,b.pcEq,pc,b.kept 20 (by decide) (by decide)]
  refine ⟨⟨by rw [c.pcEq,b.pcEq,pc,BitVec.add_assoc];rfl,
    c.stack.trans (b.kept 2 (by decide) (by decide)),?_,c.status,?_⟩,rfl⟩
  · rw [c.mem,b.value,accum_eq,b.mem,b.kept 20 (by decide) (by decide)]
  · apply Untouched.trans _ c.kept
    intro i _
    exact b.kept _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

#print axioms output_effect
end Crypto.BlsG2InSubgroup.RISCV64
