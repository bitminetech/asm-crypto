import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGate
import Proofs.KzgBatchImages.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute frameSlotAddress)
open Crypto.BlsXmd.RISCV64 (li ins br lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.KzgRecoverCellsAndKzgProofs.Image (riscvInstructions)
open Crypto.Kzg.BatchImages.RISCV64 (leave locals leave_effect)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (report effect)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Range (low high)

def errorOps : Route → List Op
  | .mismatch => [report]
  | .few => [Range.status true]
  | .many => [Range.status false, ins (.jump (-128#64)) 2]
  | .proceed => []

def leaveAt : Route → BitVec 64
  | .mismatch => 1168
  | .few => 1200
  | .many => 1104
  | .proceed => 0

theorem image :
    let code := riscvInstructions
    let decode := fun (i n : Nat) => ((code.drop i).take n).mapM decodeChunk
    let core := Crypto.AES128CTR.RISCV64.Op.core
    byteLength (code.take 359) = 1104 ∧
    decode 359 15 = some ((leave .recover).map core) ∧
    decode 390 16 = some ((errorOps .mismatch ++ leave .recover).map core) ∧
    decode 406 16 = some ((errorOps .few ++ leave .recover).map core) ∧
    decode 422 2 = some ((errorOps .many).map core) := by
  decide +kernel

private theorem preserved (s : CPU) :
    (execute low s).reg 2 = s.reg 2 ∧ (execute high s).reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [low,high,execute,li,ins,lift,br,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance]
  all_goals split <;> split <;> simp

theorem stack (s : CPU) : (runChecks s).reg 2 = s.reg 2 := by
  have eq : (first s).reg 2 = s.reg 2 := by
    rw [first,effect]
    simp (config := {decide := true}) [CPU.reg,CPU.put]
  dsimp only [runChecks,Range.run]
  split
  · split <;> simp only [(preserved _).2,(preserved _).1,eq]
  exact eq

private theorem info (s : CPU) (base : BitVec 64) (r : Route) (bad : r ≠ .proceed)
    (start : s.pc = base + offset r) :
    let t := execute (errorOps r) s
    t.pc = base + leaveAt r ∧ t.reg 10 = r.code ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals
    simp (config := {decide := true}) [errorOps,Range.status,report,execute,li,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.reg,CPU.put,CPU.advance,start,offset,leaveAt,Route.code,BitVec.add_assoc]

theorem returned {v base ptr s} (h : Entry v base ptr s)
    (space : BatchResult.required 0 ≤ v.capacity) (bad : route v ≠ .proceed) :
    let u := execute (errorOps (route v)) (runChecks s)
    let t := execute (leave .recover) u
    u.pc = base + leaveAt (route v) ∧ reference v = (t.reg 10,none) ∧
    t.reg 2 = s.reg 2 + BitVec.ofNat 64 (locals .recover + 112) ∧
    t.pc = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (locals .recover)) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress (locals .recover) s slot) := by
  let u := execute (errorOps (route v)) (runChecks s)
  obtain ⟨pc,mem⟩ := result h
  obtain ⟨pos,rc,sp,memory⟩ := info _ _ _ bad pc
  have same : u.mem = s.mem := memory.trans mem
  have stackEq : u.reg 2 = s.reg 2 := sp.trans (stack s)
  obtain ⟨val,stk,link,out,regs⟩ := leave_effect .recover u
  dsimp only
  rw [val,rc,rejection space bad,stk,link,out,stackEq,same]
  refine ⟨pos,rfl,rfl,rfl,rfl,?_⟩
  have saved : u.reg 2#5 = s.reg 2#5 := stackEq
  intro slot member
  rw [regs slot member,frameSlotAddress,frameSlotAddress,same,saved]

#print axioms image
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate
