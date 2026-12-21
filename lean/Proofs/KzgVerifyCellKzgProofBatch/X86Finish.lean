import Proofs.KzgBatchImages.X86CellCalls
import Proofs.KzgBatchImages.X86Return
import Proofs.KzgVerifyCellKzgProofBatch.Packet
import Proofs.BlsPairingCheck.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Finish
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls (calls bytes)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsPairingCheck.X86_64 (Call buffers memory Allowed instructionBound)
open VerifyBlobKzgProofBatch (packet)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect locals)

def site : CellRoutine.Call := (2317,"crypto_bls_pairing_check",-20720)
def status := [show Instr from ⟨.mov .d (.reg .rax) (.imm 0),5⟩]

theorem linked (adx : Bool) :
    let code := bytes adx .verify
    site ∈ calls adx .verify ∧ byteLength (code.take 459) = 2322 ∧
    ((code.drop 459).take 9).mapM decodeChunk =
      some (status ++ leave .cell) := by
  cases adx <;> decide +kernel

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {l : Layout} {v : Input} {a : Values} {root : Address}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def Answer (l : Layout) (v : Input) (s : Cpu) :=
  ∃ b, reference v = (0,some b) ∧ (memory s).read64 l.result = if b then 1 else 0

structure AtCall (l : Layout) (v : Input) (a : Values) (root : Address)
    (c : Call (CellRoutine.target site root)) : Prop where
  args : buffers c.cpu = pairingLayout (l.scratch v) l.result
  data : Packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) v a
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = root + 2322#64

variable {c d : Call (CellRoutine.target site root)}

theorem AtCall.inputs (h : AtCall l v a root c) :
    c.xs = packet (pairingLayout (l.scratch v) l.result).pairs (memory c.cpu) := by
  have i := c.input.data.input
  rw [h.args] at i
  exact i.unique h.data.inputs

theorem AtCall.answer (h : AtCall l v a root c) (valid : Values.Valid v cs es ps a)
    {u : Cpu} (result : c.Result u) :
    u.rip = root + 2322#64 ∧ Answer l v u := by
  have value := result.published.value
  rw [h.args,h.inputs] at value
  exact ⟨result.returned.trans h.link,h.data.answer valid value⟩

theorem paired (valid : Values.Valid v cs es ps a) (p : AtCall l v a root c)
    (q : AtCall l v a root d) (stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (left : c.Environment) (right : d.Environment) :
    ∃ u z events, events.length ≤ instructionBound 2 ∧ c.Run left events u ∧ d.Run right events z ∧
      c.Result u ∧ d.Result z ∧ Allowed c.sc events ∧ Allowed d.sc events ∧
      (u.rip = root + 2322#64 ∧ Answer l v u) ∧ (z.rip = root + 2322#64 ∧ Answer l v z) := by
  have same : c.Same d := ⟨⟨c.pc.trans d.pc.symm,stack,p.link.trans q.link.symm,
    p.args.trans q.args.symm⟩,p.inputs.trans ((p.data.same q.data).trans q.inputs.symm)⟩
  obtain ⟨u,z,events,bound,first,second,x,y,one,two⟩ := c.paired d left right same
  rw [Call.bound,p.args] at bound
  exact ⟨u,z,events,bound,first,second,x,y,one,two,p.answer valid x,q.answer valid y⟩

omit [FeatureProfile] in
private theorem zero (u : Cpu) (live : u.ms = none) :
    (execute status u).regs.get .rax = 0 := by
  simp only [status,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax _ (show Live u from live)]
  rfl

omit [FeatureProfile] in
theorem returned {u : Cpu} (pc : u.rip = root + 2322#64) (answer : Answer l v u)
    (live : u.ms = none)
    (can : canonical (u.mem.readSize .q (u.regs.get .rsp + locals .cell + 48#64)) = true) :
    let t := execute (leave .cell) (execute status u)
    u.rip = root + 2322#64 ∧ t.regs.get .rax = 0 ∧ Answer l v t ∧
    t.ms = none ∧ t.flags.df = u.flags.df ∧
    t.regs.get .rsp = u.regs.get .rsp + locals .cell + 56#64 ∧
    t.rip = u.mem.readSize .q (u.regs.get .rsp + locals .cell + 48#64) ∧ t.mem = u.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      u.mem.readSize .q (u.regs.get .rsp + locals .cell + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  have eq : execute status u = {u with regs := u.regs.set .rax 0#64, rip := u.rip + 5#64} := by
    simp only [status,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_imm .d .rax _ (show Live u from live)]
    rfl
  obtain ⟨val,rest⟩ := leave_effect .cell (execute status u) (by rw [eq]; exact live) (by rw [eq]; exact can)
  refine ⟨pc,val.trans (zero u live),?_,?_⟩
  · have mem := rest.2.2.2.2.1
    unfold Answer memory Crypto.BlsMillerLoop.X86_64.memory
    rw [mem,eq]
    exact answer
  · rw [eq] at rest ⊢
    exact rest

#print axioms linked
#print axioms paired
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Finish
