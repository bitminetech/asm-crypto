import Proofs.KzgBatchImages.RISCVCellCalls
import Proofs.KzgBatchImages.RISCVReturn
import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgFk20.RISCVHistory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.Fk20.RISCV64 (Session view)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect locals)

def site : CellRoutine.Call := (1098,"crypto_kzg_fk20",-14512)
def status := [li 10 0]

theorem linked :
    let code := bytes .recover
    site ∈ calls .recover ∧ byteLength (code.take 358) = 1102 ∧
    ((code.drop 358).take 16).mapM decodeChunk =
      some ((status ++ leave .recover).map Crypto.AES128CTR.RISCV64.Op.core) := by
  decide +kernel

variable {rom : Region → Prop} {w : Session} {l : Layout} {v : Input} {root : Address}
    {s t u : CPU} {b d : Bool}

structure AtCall (l : Layout) (v : Input) (root : Address) (w : Session) (s : CPU) : Prop where
  ready : Ready v
  cells : Canonical v
  base : w.base = CellRoutine.target site root
  request : w.req = l.child v
  coeff : Recovered v ((l.child v).coefficients (view s))
  link : s.reg 1 = root + 1102#64

def Answer (l : Layout) (v : Input) (u : CPU) :=
  reference v = (0,some (ExtendedCells.readCells l.output (view u),Fk20.readProofs l.out (view u)))

theorem AtCall.answer (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u) :
    u.pc = root + 1102#64 ∧ Answer l v u := by
  have output := result.output
  rw [h.request] at output
  exact ⟨result.pc.trans h.link,Layout.finish h.ready h.cells h.coeff output⟩

/-- The two FK20 inputs agree by uniqueness of polynomial recovery. -/
theorem paired (a : AtCall l v root w s) (z : AtCall l v root w t)
    (c : Session.Admission rom w b v.setup s) (e : Session.Admission rom w d v.setup t)
    (west : Session.Boundary rom w b s) (east : Session.Boundary rom w d t)
    (held : Session.Protected rom w s) (kept : Session.Protected rom w t)
    (env : Session.Runtime rom w s) (other : Session.Runtime rom w t) :
    ∃ x y es, Session.Execution rom w b v.setup s env es x ∧ Session.Execution rom w d v.setup t other es y ∧
      es.length ≤ Session.instructionBound ∧ Session.Allowed rom w es ∧
      Session.Outcome rom w v.setup s x ∧ Session.Outcome rom w v.setup t y ∧
      (x.pc = root + 1102#64 ∧ Answer l v x) ∧ (y.pc = root + 1102#64 ∧ Answer l v y) := by
  have same : w.req.coefficients (view s) = w.req.coefficients (view t) := by
    rw [a.request]
    exact Recovered.unique a.coeff z.coeff
  obtain ⟨x,y,es,left,right,bound,res,res',safe⟩ :=
    Session.scheduled_pair c e west east held kept env other same
  exact ⟨x,y,es,left,right,bound,safe,res,res',a.answer res,z.answer res'⟩

private theorem zero (u : CPU) :
    (execute status u).reg 10 = 0 := by
  simp (config := {decide := true}) [status,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem returned (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u) :
    let t := execute (leave .recover) (execute status u)
    u.pc = root + 1102#64 ∧ t.reg 10 = 0 ∧ Answer l v t ∧
    t.reg 2 = u.reg 2 + BitVec.ofNat 64 (locals .recover + 112) ∧
    t.pc = u.mem.read64 (u.reg 2 + BitVec.ofNat 64 (locals .recover)) &&& ~~~(1#64) ∧
    t.mem = u.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      u.mem.read64 (frameSlotAddress (locals .recover) u slot) := by
  obtain ⟨pc,answer⟩ := h.answer result
  obtain ⟨val,rest⟩ := leave_effect .recover (execute status u)
  refine ⟨pc,val.trans (zero u),?_,?_⟩
  · have mem := rest.2.2.1
    unfold Answer view
    rw [mem]
    exact answer
  · have stack : (execute status u).reg 2 = u.reg 2 := by
      simp (config := {decide := true}) [status,execute,li,ins,lift,Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
        Instruction.step,CPU.reg,CPU.put,CPU.advance]
    simpa only [frameSlotAddress,stack,show (execute status u).reg 2#5 = u.reg 2#5 from stack,
      show (execute status u).mem = u.mem from rfl] using rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Finish
