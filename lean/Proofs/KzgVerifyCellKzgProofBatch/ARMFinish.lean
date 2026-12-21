import Proofs.KzgBatchImages.ARMCellCalls
import Proofs.KzgBatchImages.ARMReturn
import Proofs.KzgVerifyCellKzgProofBatch.Packet
import Proofs.BlsPairingCheck.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsPairingCheck.ARM64 (Call buffers memory Allowed instructionBound)
open VerifyBlobKzgProofBatch (packet)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)

def site : CellRoutine.Call := (1832,"crypto_bls_pairing_check",-16544)
def status := [Arm64.Instr.moveWide .W64 .MOVZ .x0 0 0]

theorem linked :
    let code := bytes .verify
    site ∈ calls .verify ∧ byteLength (code.take 459) = 1836 ∧
    ((code.drop 459).take 9).mapM decodeChunk =
      some (status ++ leave .cell) := by
  decide +kernel

variable {l : Layout} {v : Input} {a : Values} {root : Address}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def Answer (l : Layout) (v : Input) (s : State) :=
  ∃ b, reference v = (0,some b) ∧ (memory s).read64 l.result = if b then 1 else 0

structure AtCall (l : Layout) (v : Input) (a : Values) (root : Address)
    (c : Call (CellRoutine.target site root)) : Prop where
  args : buffers c.cpu = pairingLayout (l.scratch v) l.result
  data : Packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) v a
  link : c.cpu.readReg64 .lr = root + 1836#64

variable {c d : Call (CellRoutine.target site root)}

theorem AtCall.inputs (h : AtCall l v a root c) :
    c.xs = packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) := by
  have i := c.input.data.input
  rw [h.args] at i
  exact i.unique h.data.inputs

theorem AtCall.answer (h : AtCall l v a root c) (valid : Values.Valid v cs es ps a)
    {u : Crypto.ARM64.CallFrame.State} (result : c.Result u) :
    u.cpu.pc = root + 1836#64 ∧ Answer l v u.cpu := by
  have value := result.published.value
  rw [h.args,h.inputs] at value
  exact ⟨result.returned.trans h.link,h.data.answer valid value⟩

theorem paired (valid : Values.Valid v cs es ps a) (p : AtCall l v a root c)
    (q : AtCall l v a root d) (stack : c.cpu.sp = d.cpu.sp)
    (left : c.Environment) (right : d.Environment) :
    ∃ u z events, events.length ≤ instructionBound 2 ∧ c.Run left events u ∧ d.Run right events z ∧
      c.Result u ∧ d.Result z ∧ Allowed c.sc events ∧ Allowed d.sc events ∧
      (u.cpu.pc = root + 1836#64 ∧ Answer l v u.cpu) ∧ (z.cpu.pc = root + 1836#64 ∧ Answer l v z.cpu) := by
  have same : c.Same d := ⟨⟨c.pc.trans d.pc.symm,stack,p.link.trans q.link.symm,
    p.args.trans q.args.symm⟩,p.inputs.trans ((p.data.same q.data).trans q.inputs.symm)⟩
  obtain ⟨u,z,events,bound,first,second,x,y,one,two⟩ := c.paired d left right same
  rw [Call.bound,p.args] at bound
  exact ⟨u,z,events,bound,first,second,x,y,one,two,p.answer valid x,q.answer valid y⟩

private theorem zero (u : State) :
    (runDecoded status u).readReg64 .x0 = 0 := by
  simp (config := {decide := true}) [status,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write]

theorem returned {u : State} (pc : u.pc = root + 1836#64) (answer : Answer l v u)
    (live : u.status = .Running)
    (align : ((frameBase .cell u &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, u.mem.canRead (frameBase .cell u + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded (leave .cell) (runDecoded status u)
    u.pc = root + 1836#64 ∧ t.readReg64 .x0 = 0 ∧ Answer l v t ∧
    t.status = .Running ∧
    t.sp = frameBase .cell u + 96#64 ∧ t.pc = u.mem.read64 (frameBase .cell u + 8#64) ∧
    t.mem = u.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      u.mem.read64 (frameBase .cell u + BitVec.ofNat 64 (8 * i.val)) := by
  obtain ⟨val,health,rest⟩ := leave_effect .cell (runDecoded status u) align read
  refine ⟨pc,val.trans (zero u),?_,health.trans live,?_⟩
  · have mem := rest.2.2.1
    unfold Answer memory Crypto.BlsMillerLoop.ARM64.memory
    rw [mem]
    exact answer
  · exact rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Finish
