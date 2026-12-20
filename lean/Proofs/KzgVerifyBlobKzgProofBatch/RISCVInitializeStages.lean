import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


structure Start (ctx : Context) (s : CPU) : Prop extends Step ctx s

def loadedArgs (s : CPU) := execute payload s
def scaled (s : CPU) := execute strides (loadedArgs s)
def stored (s : CPU) := execute slots (scaled s)

attribute [local irreducible] execute

theorem cpu_eq (s : CPU) : cpu s = execute finish (stored s) := by
  unfold cpu ops stored scaled loadedArgs
  simp only [execute_append]

attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : CPU}

theorem Start.payload (_h : Start ctx s) :
    let t := loadedArgs s
    t.reg 2 = s.reg 2 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 11 + s.mem.read64 (s.reg 11 + 8#64) ∧
    t.reg 19 = s.reg 12 + s.mem.read64 (s.reg 12 + 8#64) ∧
    t.reg 20 = s.reg 13 + s.mem.read64 (s.reg 13 + 8#64) ∧
    t.reg 21 = s.reg 21 + 8#64 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.pc = s.pc + 26#64 ∧
    t.mem = s.mem := by
  rw [loadedArgs]
  exact payload_effect s

theorem Start.strides (_h : Start ctx s) :
    let t := scaled s
    Keep (loadedArgs s) t ∧ t.mem = (loadedArgs s).mem ∧ t.pc = (loadedArgs s).pc + 32#64 ∧
    t.reg 25 = (loadedArgs s).reg 21 + 532480#64 ∧
    t.reg 26 = (loadedArgs s).reg 21 + 532480#64 + (loadedArgs s).reg 23 * 144#64 ∧
    t.reg 27 = (loadedArgs s).reg 21 + 532480#64 + (loadedArgs s).reg 23 * 144#64 + (loadedArgs s).reg 23 * 144#64 ∧
    t.reg 8 = (loadedArgs s).reg 21 + 532480#64 + (loadedArgs s).reg 23 * 144#64 + (loadedArgs s).reg 23 * 144#64 + ((loadedArgs s).reg 23 <<< 5) ∧
    t.reg 6 = (loadedArgs s).reg 23 * 144#64 ∧
    t.reg 7 = (loadedArgs s).reg 23 <<< 5 := by
  rw [scaled]
  exact strides_effect (loadedArgs s)

theorem Start.slots (_h : Start ctx s) :
    let t := stored s
    Keep (scaled s) t ∧ t.mem = slotMem (scaled s) ∧ t.pc = (scaled s).pc + 18#64 ∧
    t.reg 5 = (scaled s).reg 8 + (scaled s).reg 7 + (scaled s).reg 7 + (scaled s).reg 7 + (scaled s).reg 6 ∧
    t.reg 25 = (scaled s).reg 25 ∧ t.reg 26 = (scaled s).reg 26 ∧ t.reg 27 = (scaled s).reg 27 ∧ t.reg 8 = (scaled s).reg 8 := by
  rw [stored]
  exact slots_effect (scaled s)

theorem Start.finish (_h : Start ctx s) :
    let t := cpu s
    Keep (stored s) t ∧ t.pc = (stored s).pc + 18#64 ∧
    t.reg 25 = (stored s).reg 25 ∧ t.reg 26 = (stored s).reg 26 ∧ t.reg 27 = (stored s).reg 27 ∧ t.reg 8 = (stored s).reg 8 ∧
    t.reg 24 = 0 ∧
    t.mem = (stored s).mem.write64 ((stored s).reg 2 + 32#64)
      ((stored s).reg 5 + 160#64 * (stored s).reg 23 + 88#64) := by
  rw [cpu_eq]
  exact finish_effect (stored s)


#print axioms Start.payload
#print axioms Start.strides
#print axioms Start.slots
#print axioms Start.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
