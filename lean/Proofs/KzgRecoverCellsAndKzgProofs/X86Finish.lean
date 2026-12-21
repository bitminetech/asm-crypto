import Proofs.KzgBatchImages.X86CellCalls
import Proofs.KzgBatchImages.X86Return
import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgFk20.X86History

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.Fk20.X86_64 (Session view)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect locals)

def site : CellRoutine.Call := (1329,"crypto_kzg_fk20",-4112)
def status := [show Instr from ⟨.mov .d (.reg .rax) (.imm 0),5⟩]

theorem linked (adx : Bool) :
    let code := bytes adx .recover
    site ∈ calls adx .recover ∧ byteLength (code.take 276) = 1334 ∧
    ((code.drop 276).take 9).mapM decodeChunk =
      some (status ++ leave .recover) := by
  cases adx <;> decide +kernel

variable {rom : Region → Prop} {w : Session} {l : Layout} {v : Input} {root : Address}
    {s t u : Cpu} {b d : Bool}

structure AtCall (l : Layout) (v : Input) (root : Address) (w : Session) (s : Cpu) : Prop where
  ready : Ready v
  cells : Canonical v
  base : w.base = CellRoutine.target site root
  request : w.req = l.child v
  coeff : Recovered v ((l.child v).coefficients (view s))
  link : s.mem.readSize .q (s.regs.get .rsp) = root + 1334#64

def Answer (l : Layout) (v : Input) (u : Cpu) :=
  reference v = (0,some (ExtendedCells.readCells l.output (view u),Fk20.readProofs l.out (view u)))

theorem AtCall.answer (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u) :
    u.rip = root + 1334#64 ∧ Answer l v u := by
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
      (x.rip = root + 1334#64 ∧ Answer l v x) ∧ (y.rip = root + 1334#64 ∧ Answer l v y) := by
  have same : w.req.coefficients (view s) = w.req.coefficients (view t) := by
    rw [a.request]
    exact Recovered.unique a.coeff z.coeff
  obtain ⟨x,y,es,left,right,bound,res,res',safe⟩ :=
    Session.scheduled_pair c e west east held env other same
  exact ⟨x,y,es,left,right,bound,safe,res,res',a.answer res,z.answer res'⟩

private theorem zero (u : Cpu) (live : u.ms = none) :
    (execute status u).regs.get .rax = 0 := by
  simp only [status,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax _ (show Live u from live)]
  rfl

theorem returned (h : AtCall l v root w s) (result : Session.Outcome rom w v.setup s u)
    (can : canonical (u.mem.readSize .q (u.regs.get .rsp + locals .recover + 48#64)) = true) :
    let t := execute (leave .recover) (execute status u)
    u.rip = root + 1334#64 ∧ t.regs.get .rax = 0 ∧ Answer l v t ∧
    t.ms = none ∧ t.flags.df = u.flags.df ∧
    t.regs.get .rsp = u.regs.get .rsp + locals .recover + 56#64 ∧
    t.rip = u.mem.readSize .q (u.regs.get .rsp + locals .recover + 48#64) ∧ t.mem = u.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      u.mem.readSize .q (u.regs.get .rsp + locals .recover + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  obtain ⟨pc,answer⟩ := h.answer result
  have eq : execute status u = {u with regs := u.regs.set .rax 0#64, rip := u.rip + 5#64} := by
    simp only [status,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_imm .d .rax _ (show Live u from result.live)]
    rfl
  obtain ⟨val,rest⟩ := leave_effect .recover (execute status u) (by rw [eq]; exact result.live) (by rw [eq]; exact can)
  refine ⟨pc,val.trans (zero u result.live),?_,?_⟩
  · have mem := rest.2.2.2.2.1
    unfold Answer view
    rw [mem,eq]
    exact answer
  · rw [eq] at rest ⊢
    exact rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Finish
