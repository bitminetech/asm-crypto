import Proofs.KzgRecoverCellsAndKzgProofs.ARMGate
import Proofs.KzgBatchImages.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate
open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (byteLength)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.KzgRecoverCellsAndKzgProofs.Image (arm64Instructions)
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect)
open Crypto.Kzg.BatchImages.ARM64.Lengths (report)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Range (low high)

def errorOps : Route → List Instr
  | .mismatch => [report]
  | .few => [Range.status true]
  | .many => [Range.status false]
  | .proceed => []

theorem image (r : Route) (bad : r ≠ .proceed) :
    let i := (offset r).toNat / 4
    byteLength (arm64Instructions.take i) = (offset r).toNat ∧
    ((arm64Instructions.drop i).take 8).mapM decodeChunk =
      some (errorOps r ++ leave .recover) := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals decide +kernel

private theorem preserved (s : State) :
    (runDecoded low s).sp = s.sp ∧ (runDecoded high s).sp = s.sp := by
  simp [low,high,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.advancePC,State.setPC,State.setPState]
  all_goals split <;> split <;> exact ⟨rfl,rfl⟩

theorem stack {v base ptr s} (h : Entry v base ptr s) : (runChecks s).sp = s.sp := by
  have eq := (first_effect h).2.2.2.1
  dsimp only [runChecks,Range.run]
  split
  · split <;> simp only [(preserved _).2,(preserved _).1,eq]
  exact eq

private theorem info (s : State) (r : Route) (bad : r ≠ .proceed) :
    let a := runDecoded (errorOps r) s
    a.pc = s.pc + 4#64 ∧ a.readReg64 .x0 = r.code ∧
    a.mem = s.mem ∧ a.sp = s.sp ∧ a.status = s.status := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem returned {v base ptr s} (h : Entry v base ptr s)
    (space : BatchResult.required 0 ≤ v.capacity) (bad : route v ≠ .proceed)
    (align : ((s.sp &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let u := runDecoded (errorOps (route v)) (runChecks s)
    let t := runDecoded (leave .recover) u
    u.pc = base + offset (route v) + 4#64 ∧ reference v = (t.readReg64 .x0,none) ∧
    t.status = s.status ∧ t.sp = s.sp + 96#64 ∧ t.pc = s.mem.read64 (s.sp + 8#64) ∧
    t.mem = s.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
  let u := runDecoded (errorOps (route v)) (runChecks s)
  obtain ⟨pc,mem,ok⟩ := result h
  obtain ⟨pos,rc,memory,sp,live⟩ := info (runChecks s) _ bad
  have same : u.mem = s.mem := memory.trans mem
  have healthEq : u.status = s.status := live.trans ok
  have fb : BatchImages.ARM64.frameBase .recover u = s.sp := sp.trans (stack h)
  obtain ⟨val,health,stk,link,out,regs⟩ := leave_effect .recover u
    (by rwa [fb]) (by rw [fb,same]; exact read)
  dsimp only
  rw [pos,pc,val,rc,rejection space bad,health,healthEq,stk,link,out,fb,same]
  rw [fb,same] at regs
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,regs⟩

#print axioms image
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate
