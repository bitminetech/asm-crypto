import Proofs.KzgBatchImages.RISCVCellCalls
import Proofs.KzgBatchImages.RISCVReturn
import Proofs.KzgVerifyCellKzgProofBatch.Packet
import Proofs.BlsPairingCheck.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsPairingCheck.RISCV64 (buffers memory Allowed instructionBound Begin Placement Inputs Path Outcome SamePublic serial)
open VerifyBlobKzgProofBatch (packet)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect locals)

def site : CellRoutine.Call := (1328,"crypto_bls_pairing_check",-16160)
def status := [ins (.addi 2 2 (-176#64)) 2,li 10 0]

theorem linked :
    let code := bytes .verify
    site ∈ calls .verify ∧ byteLength (code.take 448) = 1332 ∧
    ((code.drop 448).take 17).mapM decodeChunk =
      some ((status ++ leave .cell).map Crypto.AES128CTR.RISCV64.Op.core) := by
  decide +kernel

variable {l : Layout} {v : Input} {a : Values} {root : Address}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def Answer (l : Layout) (v : Input) (s : CPU) :=
  ∃ b, reference v = (0,some b) ∧ (memory s).read64 l.result = if b then 1 else 0

/-- The pairing packet sits in the caller's writable scratch region. The
callee uses the enclosing scope for its complete serial path. -/
structure Call (base : Address) where
  cpu : CPU
  xs : List Crypto.BlsPairingCheck.Pair
  sc : Crypto.Baseline.BorrowScope
  entry : Begin cpu sc
  input : Inputs cpu sc (buffers cpu) xs
  placed : Placement cpu sc
  pc : cpu.pc = base

abbrev Call.Result {base : Address} (c : Call base) (u : CPU) := Outcome c.cpu u c.xs
abbrev Call.Run {base : Address} (c : Call base) := Path c.cpu c.sc c.cpu

structure AtCall (l : Layout) (v : Input) (a : Values) (root : Address)
    (c : Call (CellRoutine.target site root)) : Prop where
  args : buffers c.cpu = pairingLayout (l.scratch v) l.result
  data : Packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) v a
  link : c.cpu.reg 1 = root + 1332#64

variable {c d : Call (CellRoutine.target site root)}

theorem AtCall.inputs (h : AtCall l v a root c) :
    c.xs = packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) := by
  have i := c.input.data.input
  rw [h.args] at i
  exact i.unique h.data.inputs

theorem AtCall.answer (h : AtCall l v a root c) (valid : Values.Valid v cs es ps a)
    {u : CPU} (result : c.Result u) :
    u.pc = root + 1332#64 ∧ Answer l v u := by
  have value := result.value
  rw [h.args,h.inputs] at value
  exact ⟨result.link.trans h.link,h.data.answer valid value⟩

theorem paired (valid : Values.Valid v cs es ps a) (p : AtCall l v a root c)
    (q : AtCall l v a root d) (stack : c.cpu.reg 2 = d.cpu.reg 2)
    :
    ∃ u z events, events.length ≤ instructionBound 2 ∧ c.Run events u ∧ d.Run events z ∧
      c.Result u ∧ d.Result z ∧ Allowed c.sc events ∧ Allowed d.sc events ∧
      (u.pc = root + 1332#64 ∧ Answer l v u) ∧ (z.pc = root + 1332#64 ∧ Answer l v z) := by
  have same : SamePublic c.cpu d.cpu ∧ c.xs = d.xs := ⟨⟨c.pc.trans d.pc.symm,stack,p.link.trans q.link.symm,
    p.args.trans q.args.symm⟩,p.inputs.trans ((p.data.same q.data).trans q.inputs.symm)⟩
  have input := d.input
  rw [← same.2] at input
  obtain ⟨u,z,events,bound,first,second,x,y⟩ := serial c.entry d.entry same.1 c.input input
  rw [same.2] at y
  rw [p.args] at bound
  exact ⟨u,z,events,bound,first,second,x,y,first.rights,second.rights,p.answer valid x,q.answer valid y⟩

private theorem zero (u : CPU) :
    (execute status u).reg 10 = 0 := by
  simp (config := {decide := true}) [status,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem returned {u : CPU} (pc : u.pc = root + 1332#64) (answer : Answer l v u) :
    let t := execute (leave .cell) (execute status u)
    u.pc = root + 1332#64 ∧ t.reg 10 = 0 ∧ Answer l v t ∧
    t.reg 2 = u.reg 2 + 112#64 ∧
    t.pc = u.mem.read64 (u.reg 2) &&& ~~~(1#64) ∧
    t.mem = u.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      u.mem.read64 (frameSlotAddress 0 u slot) := by
  obtain ⟨val,rest⟩ := leave_effect .cell (execute status u)
  refine ⟨pc,val.trans (zero u),?_,?_⟩
  · have mem := rest.2.2.1
    unfold Answer memory Crypto.BlsMillerLoop.RISCV64.memory
    rw [mem]
    exact answer
  · have stack : (execute status u).reg 2 = u.reg 2 + (-176#64) := by
      simp (config := {decide := true}) [status,execute,li,ins,lift,Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
        Instruction.step,CPU.reg,CPU.put,CPU.advance]
    have stack' : (execute status u).reg 2#5 = u.reg 2#5 + (-176#64) := stack
    have cancel (x : Address) : 18446744073709551440#64 + (176#64 + x) = x := by bv_omega
    simpa [frameSlotAddress,Crypto.Poly1305.RISCV64.savedOffset,stack,stack',locals,cancel,
      show (execute status u).mem = u.mem from rfl,BitVec.add_assoc,BitVec.ofNat_add] using rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Finish
