import Proofs.KzgBatchImages.IndexFlow
import Proofs.KzgBatchImages.ARMIndex
import Proofs.KzgBatchImages.ARMCellCalls
import Proofs.KzgBatchImages.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6400000
namespace Crypto.Kzg.BatchImages.IndexCheck.ARM64

open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls (calls bytes)
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.Keccak256 (byteLength)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)

open Request (ifVerify)

def site (q : Request) : CellRoutine.Call :=
  (ifVerify q 164 132,"crypto_kzg_check_cell_indices",ifVerify q (-672) (-2928))

theorem dispatch (q : Request) (root : Address) :
    site q ∈ calls q.routine ∧ CellRoutine.target (site q) root = target q root ∧
    CellRoutine.link 4 (site q) root = resume q root := by
  cases q <;> exact ⟨List.mem_cons_self,by simp [site,ifVerify,target,CellRoutine.target,BitVec.sub_eq_add_neg],rfl⟩

def test (q : Request) : List Instr :=
  [.cbz .W64 true .x0 (ifVerify q 1672 940)]

theorem linked (q : Request) :
    let code := bytes q.routine
    let i : Nat := ifVerify q 42 34
    let j : Nat := ifVerify q 460 269
    byteLength (code.take i) = ifVerify q 168 136 ∧
    ((code.drop i).take 1).mapM decodeChunk = some (test q) ∧
    byteLength (code.take j) = ifVerify q 1840 1076 ∧
    ((code.drop j).take (ifVerify q 8 7)).mapM decodeChunk =
      some (leave q.wrapper) := by
  cases q <;> simp only [test,ifVerify,Request.routine,Request.wrapper] <;> decide +kernel

theorem gate (q : Request) (s : State) :
    runDecoded (test q) s = s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else ifVerify q 1672 940) := by
  simp (config := {decide := true}) [test,runDecoded,execInstWithSvc,State.readReg,State.advancePC,State.setPC]
  split <;> rfl

theorem gate_log (q : Request) (s : State) :
    decodedEvents (test q) s = [⟨s.pc,(runDecoded (test q) s).pc,s.sp,s.sp,[]⟩] := by
  simp [test,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,State.setPC]
  split <;> rfl

theorem route {q : Request} {root : Address} {s : State}
    (pc : s.pc = resume q root) (rc : q.Result (s.readReg64 .x0)) :
    let t := runDecoded (test q) s
    (t.pc = root + ifVerify q 172 140 ∧ q.Continue) ∨
    (t.pc = root + ifVerify q 1840 1076 ∧ q.Reject ∧ s.readReg64 .x0 = 16) := by
  dsimp only
  rw [gate q s]
  rcases rc with ⟨ok,go⟩ | ⟨bad,fail,_⟩
  · refine .inl ⟨?_,go⟩
    rw [ok,if_pos rfl,pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc,State.setPC]
  · refine .inr ⟨?_,fail,bad⟩
    rw [bad,if_neg (by decide),pc]
    cases q <;> simp [resume,ifVerify,BitVec.add_assoc,State.setPC]

theorem trace_eq {q r : Request} (same : q.Same r) (b : ListBuffer) (root sp : Address) :
    trace b q root sp = trace b r root sp := by
  obtain ⟨kind,eq⟩ := same
  cases q <;> cases r <;> simp only [Request.routine] at kind <;> try contradiction
  all_goals simp only [trace,target,data,resume,eq]

theorem Entry.paired {b : ListBuffer} {q r : Request} {root sp : Address} {s t : State}
    (a : Entry b q root sp s) (d : Entry b r root sp t) (same : q.Same r)
    (left : a.call.Environment) (right : d.call.Environment) :
    ∃ u w events, ScheduledExecution (Crypto.KzgCellIndices.ARM64.image (target q root)) left 0 s events u ∧
      ScheduledExecution (Crypto.KzgCellIndices.ARM64.image (target r root)) right 0 t events w ∧
      events.length ≤ 5 * q.indices.length + 4 ∧ u.pc = resume q root ∧ w.pc = resume r root ∧
      q.Result (u.readReg64 .x0) ∧ r.Result (w.readReg64 .x0) ∧ u.readReg64 .x0 = w.readReg64 .x0 := by
  obtain ⟨_,u,_,pa,bound,_,pc,rc,_⟩ := a.run left
  obtain ⟨_,w,_,pd,_,_,pc',rc',_⟩ := d.run right
  rw [← trace_eq same b root sp] at pd
  exact ⟨u,w,_,pa,pd,bound,pc,pc',rc,rc',rc.same rc' same⟩

theorem returned {q : Request} {root : Address} {s : State}
    (pc : s.pc = resume q root) (rc : q.Result (s.readReg64 .x0)) (bad : s.readReg64 .x0 ≠ 0)
    (align : ((frameBase q.wrapper s &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (frameBase q.wrapper s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let u := runDecoded (test q) s
    let t := runDecoded (leave q.wrapper) u
    u.pc = root + ifVerify q 1840 1076 ∧ q.Reject ∧
    t.readReg64 .x0 = 16 ∧ t.status = s.status ∧
    t.sp = frameBase q.wrapper s + 96#64 ∧ t.pc = s.mem.read64 (frameBase q.wrapper s + 8#64) ∧
    t.mem = s.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (frameBase q.wrapper s + BitVec.ofNat 64 (8 * i.val)) := by
  have reject : ¬ q.Continue := by
    intro cont
    exact (bad (rc.same (q := q) (r := q) (.inl ⟨rfl,cont⟩) ⟨rfl,rfl⟩))
  obtain ⟨dest,fail,code⟩ := (route pc rc).resolve_left (fun h => reject h.2)
  refine ⟨dest,fail,?_⟩
  rw [gate q s]
  obtain ⟨value,rest⟩ := leave_effect q.wrapper
    (s.setPC (s.pc + if s.readReg64 .x0 = 0 then 4#64 else ifVerify q 1672 940)) align read
  exact ⟨value.trans code,rest⟩

#print axioms returned
#print axioms Entry.paired
#print axioms dispatch
#print axioms linked
#print axioms gate_log
#print axioms route
#print axioms trace_eq
end Crypto.Kzg.BatchImages.IndexCheck.ARM64
