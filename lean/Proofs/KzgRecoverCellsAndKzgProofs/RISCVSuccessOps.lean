import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPublishAfter
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFinish
import Proofs.KzgRecoverCellsAndKzgProofs.RecoveredBuffer
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Success

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

open Publish (After)
open Blocks (returned returnLog)

def offset : Nat := 1102
def code := Finish.status

def checked :=
  Placed.checkFragment .recover offset (code.map lower)

theorem linked : checked = true := by
  decide +kernel

def Grants (_c : Context) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants (code.map lower) s

theorem replay {c : Context} (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 offset)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (observations code s) (execute code s) := by
  have path := Placed.fragment_replay (off := offset) (ops := code.map lower)
    (linked) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU}

def mark (s : CPU) := execute Finish.status s
def events (s : CPU) := observations Finish.status s

theorem effect (h : After c l v u s) :
    (mark s).pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    (mark s).reg 2 = (stack u).body ∧ (mark s).mem = s.mem ∧
    (mark s).reg 10 = 0 := by
  simp (config := {decide := true}) [mark,Finish.status,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,h.site,Blocks.offset,BitVec.add_assoc]
  exact h.top

theorem same (h : After c l v u s) (k : After c l v w t) :
    events s = events t := by
  simp [events,Finish.status,observations,li,ins,lift,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,h.site,k.site]

#print axioms linked
#print axioms replay
#print axioms effect
#print axioms same
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Success
