import Proofs.KzgVerifyCellKzgProofBatch.RISCVCounts
import Proofs.KzgBatchImages.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks
open Counts
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute frameSlotAddress)
open Crypto.BlsXmd.RISCV64 (ins li lift)
open Crypto.Kzg.BatchImages.RISCV64 (leave locals leave_effect)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (report matchesImage linked)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.KzgVerifyCellKzgProofBatch.Image (riscvInstructions)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def errorOps : List Op := [report,ins (.jump (-36#64)) 2]

theorem image : (∀ k : Field, matchesImage riscvInstructions k.key) ∧
    byteLength (riscvInstructions.take 33) = checks.accept.toNat ∧
    byteLength (riscvInstructions.take 450) = 1336 ∧
    ((riscvInstructions.drop 450).take 15).mapM decodeChunk =
      some ((leave .cell).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    ((riscvInstructions.drop 467).take 2).mapM decodeChunk =
      some (errorOps.map Crypto.AES128CTR.RISCV64.Op.core) := by
  refine ⟨fun k => by cases k <;> exact linked _,?_⟩
  decide +kernel

def restore (s : CPU) := execute errorOps s

private theorem restore_effect (s : CPU) :
    (restore s).reg 10 = 15 ∧ (restore s).pc = s.pc - 34#64 ∧
    (restore s).reg 2 = s.reg 2 ∧ (restore s).mem = s.mem := by
  simp (config := {decide := true}) [restore,errorOps,report,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem returned (v : Input) (base stack : Word) (ptr : Field → Word) (s : CPU)
    (valid : Valid v stack ptr (frame s)) (entry : s.pc = base + 64#64)
    (space : BatchResult.required v.commitments.size ≤ v.capacity) (bad : ¬ Matches v) :
    let u := restore (checks.run base s).1
    let t := execute (leave .cell) u
    u.pc = base + 1336#64 ∧ reference v = (t.reg 10,none) ∧
    t.reg 2 = s.reg 2 + BitVec.ofNat 64 (locals .cell + 112) ∧
    t.pc = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (locals .cell)) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress (locals .cell) s slot) := by
  let r := rule v base stack ptr
  obtain ⟨pc,fr,_⟩ := r.paired (s := s) (t := s) valid valid entry entry
  rw [if_neg bad] at pc
  have result := r.rejected valid entry space pc
  let a := (checks.run base s).1
  change a.pc = base + 1370#64 at pc
  obtain ⟨rc,pos,sp,mem⟩ := restore_effect a
  have memory := mem.trans (show a.mem = s.mem from congrArg Frame.mem fr)
  have stackEq := sp.trans (show a.reg 2 = s.reg 2 from congrArg Frame.stack fr)
  obtain ⟨val,stk,link,out,regs⟩ := leave_effect .cell (restore a)
  dsimp only
  rw [val,rc,result,stk,link,out,stackEq,memory]
  refine ⟨?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [pos,pc]
    bv_omega
  · have saved : (restore a).reg 2#5 = s.reg 2#5 := stackEq
    intro slot member
    rw [regs slot member,frameSlotAddress,frameSlotAddress,memory,saved]

#print axioms image
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks
