import Proofs.KzgVerifyCellKzgProofBatch.ARMCounts
import Proofs.KzgBatchImages.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks
open Counts
open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave frameBase leave_effect)
open Crypto.Kzg.BatchImages.ARM64.Lengths (report matchesImage linked)
open Crypto.Keccak256 (byteLength)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.KzgVerifyCellKzgProofBatch.Image (arm64Instructions)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def errorOps : List Instr := [report,.b (-44#64)]

theorem image : (∀ k : Field, matchesImage arm64Instructions k.key) ∧
    byteLength (arm64Instructions.take 31) = checks.accept.toNat ∧
    byteLength (arm64Instructions.take 460) = 1840 ∧
    ((arm64Instructions.drop 460).take 8).mapM decodeChunk = some (leave .cell) ∧
    ((arm64Instructions.drop 470).take 2).mapM decodeChunk = some errorOps := by
  refine ⟨fun k => by cases k <;> exact linked _,?_⟩
  decide +kernel

def restore (s : State) := runDecoded errorOps s

private theorem restore_effect (s : State) :
    (restore s).readReg64 .x0 = 15 ∧ (restore s).pc = s.pc - 40#64 ∧
    (restore s).sp = s.sp ∧ (restore s).mem = s.mem ∧ (restore s).status = s.status := by
  simp (config := {decide := true}) [restore,errorOps,report,runDecoded,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write,State.setPC,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem returned (v : Input) (base stack : Word) (ptr : Field → Word) (s : State)
    (valid : Valid v stack ptr (frame s)) (entry : s.pc = base + 88#64)
    (space : BatchResult.required v.commitments.size ≤ v.capacity) (bad : ¬ Matches v)
    (align : ((frameBase .cell s &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (frameBase .cell s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let u := restore (checks.run base s).1
    let t := runDecoded (leave .cell) u
    u.pc = base + 1840#64 ∧ reference v = (t.readReg64 .x0,none) ∧ t.status = s.status ∧
    t.sp = frameBase .cell s + 96#64 ∧ t.pc = s.mem.read64 (frameBase .cell s + 8#64) ∧
    t.mem = s.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (frameBase .cell s + BitVec.ofNat 64 (8 * i.val)) := by
  let r := rule v base stack ptr
  obtain ⟨pc,fr,_⟩ := r.paired (s := s) (t := s) valid valid entry entry
  rw [if_neg bad] at pc
  have result := r.rejected valid entry space pc
  let a := (checks.run base s).1
  change a.pc = base + 1880#64 at pc
  obtain ⟨rc,pos,sp,mem,ok⟩ := restore_effect a
  have fb : frameBase .cell (restore a) = frameBase .cell s := by
    simp only [frameBase,sp,show a.sp = s.sp from congrArg Frame.stack fr]
  have memory := mem.trans (show a.mem = s.mem from congrArg Frame.mem fr)
  have health := ok.trans (show a.status = s.status from congrArg Frame.status fr)
  obtain ⟨val,live,stk,link,out,regs⟩ := leave_effect .cell (restore a)
    (by rwa [fb]) (by rw [fb,memory]; exact read)
  dsimp only
  rw [val,rc,result,live,health,stk,link,out,fb,memory]
  rw [fb,memory] at regs
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,regs⟩
  rw [pos,pc]
  bv_omega

#print axioms image
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks
