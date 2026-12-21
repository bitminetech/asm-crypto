import Proofs.KzgBatchImages.ARMCellCalls
import Proofs.KzgBatchImages.ARMReturn
import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgFk20.ARMHistory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.Fk20.ARM64 (Session view)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)

def site : CellRoutine.Call := (1068,"crypto_kzg_fk20",-3904)
def status := [Arm64.Instr.moveWide .W64 .MOVZ .x0 0 0]

theorem linked :
    let code := bytes .recover
    site ∈ calls .recover ∧ byteLength (code.take 268) = 1072 ∧
    ((code.drop 268).take 8).mapM decodeChunk =
      some (status ++ leave .recover) := by
  decide +kernel

variable {rom : Region → Prop} {w : Session} {l : Layout} {v : Input} {root : Address}
    {s t u : State} {b d : Bool}

structure AtCall (l : Layout) (v : Input) (root : Address) (w : Session) (s : State) : Prop where
  ready : Ready v
  cells : Canonical v
  base : w.base = CellRoutine.target site root
  request : w.req = l.child v
  coeff : Recovered v ((l.child v).coefficients (view s))
  link : s.readReg64 .lr = root + 1072#64

def Answer (l : Layout) (v : Input) (u : State) :=
  reference v = (0,some (ExtendedCells.readCells l.output (view u),Fk20.readProofs l.out (view u)))

theorem AtCall.answer (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u) :
    u.pc = root + 1072#64 ∧ Answer l v u := by
  have output := result.output
  rw [h.request] at output
  exact ⟨result.pc.trans h.link,Layout.finish h.ready h.cells h.coeff output⟩

/-- The two FK20 inputs agree by uniqueness of polynomial recovery. -/
theorem paired (a : AtCall l v root w s) (z : AtCall l v root w t)
    (c : Session.Admission rom w b v.setup s) (e : Session.Admission rom w d v.setup t)
    (west : Session.Boundary rom w b s) (east : Session.Boundary rom w d t)
    (held : Session.Protected rom w) (env other : Session.Ambient rom w) :
    ∃ x y es, Session.Execution rom w b v.setup s env es x ∧ Session.Execution rom w d v.setup t other es y ∧
      es.length ≤ Session.instructionBound ∧ Session.Allowed rom w es ∧
      Session.Outcome rom w v.setup s x ∧ Session.Outcome rom w v.setup t y ∧
      (x.pc = root + 1072#64 ∧ Answer l v x) ∧ (y.pc = root + 1072#64 ∧ Answer l v y) := by
  have same : w.req.coefficients (view s) = w.req.coefficients (view t) := by
    rw [a.request]
    exact Recovered.unique a.coeff z.coeff
  obtain ⟨x,y,es,left,right,bound,res,res',safe⟩ :=
    Session.scheduled_pair c e west east held env other same (a.link.trans z.link.symm)
  exact ⟨x,y,es,left,right,bound,safe,res,res',a.answer res,z.answer res'⟩

private theorem zero (u : State) :
    (runDecoded status u).readReg64 .x0 = 0 := by
  simp (config := {decide := true}) [status,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write]

theorem returned (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u)
    (align : ((frameBase .recover u &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, u.mem.canRead (frameBase .recover u + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded (leave .recover) (runDecoded status u)
    u.pc = root + 1072#64 ∧ t.readReg64 .x0 = 0 ∧ Answer l v t ∧
    t.status = .Running ∧
    t.sp = frameBase .recover u + 96#64 ∧ t.pc = u.mem.read64 (frameBase .recover u + 8#64) ∧
    t.mem = u.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      u.mem.read64 (frameBase .recover u + BitVec.ofNat 64 (8 * i.val)) := by
  obtain ⟨pc,answer⟩ := h.answer result
  obtain ⟨val,live,rest⟩ := leave_effect .recover (runDecoded status u) align read
  refine ⟨pc,val.trans (zero u),?_,live.trans result.live,?_⟩
  · have mem := rest.2.2.1
    unfold Answer view
    rw [mem]
    exact answer
  · exact rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Finish
