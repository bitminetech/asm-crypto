import Proofs.BlsExpandMessageXmd.ARMResult

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline hiding Address
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

structure Call (base : Address) where
  context : Context
  entry : wrapper context = base
  cpu : State
  fpcr : BitVec 32
  baseAligned : base.toNat % 4 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  code : Loaded context cpu
  request : Request context (context.cpu cpu)
  front : Front base (context.cpu cpu)

variable {base : Address}

abbrev Call.Environment (a : Call base) := BorrowEnvironment a.context.sc (fun _ => True)

theorem Call.ready (a : Call base) : Front (wrapper a.context) (a.context.cpu a.cpu) := by
  rw [a.entry]
  exact a.front

def Call.Run (a : Call base) (env : a.Environment) (log : List InstructionObservation)
    (out : Machine) : Prop :=
  Schedule a.context.code env a.context.image.fast a.context.sha modelStep (modelEnvironment env)
    0 ⟨a.cpu,a.fpcr⟩ log out

def Call.Result (a : Call base) (out : Machine) : Prop :=
  out.fpcr = a.fpcr ∧ ARM64.Result a.request out.cpu

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧ Trace a.request log ∧
      ∀ e ∈ log, CallAccess a.context.sc (observedAccessEvent e) := by
  obtain ⟨t,log,path,post,trace⟩ := a.request.run a.ready a.code
  obtain ⟨out,ran,reg,mem,access⟩ := path.scheduled env a.fpcr 0 a.cpu rfl (fun _ _ => rfl)
  exact ⟨⟨out,a.fpcr⟩,log,ran,⟨rfl,post.transport path reg mem⟩,trace,access⟩

noncomputable def specification : BorrowedNative where
  State := Machine
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun a => a.context.sc
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Call.Result
  stepBound := fun a => a.request.bound
  scheduled := Call.Run
  costed := fun a env profile log out cost => a.Run env log out ∧ cost = (log.map profile).sum
  samePublic := fun a b => SameRequest a.request b.request

theorem complete_wrapper : specification.Complete := by
  intro base a env
  obtain ⟨out,log,run,result,tr,access⟩ := Call.execute a env
  refine ⟨out,log,run,tr.bound,result,?_⟩
  intro e hit x h
  obtain rfl := List.mem_singleton.mp h
  exact access e hit

theorem timing_wrapper : specification.Timing := by
  intro base a b ea eb same profile
  change Call base at a b
  obtain ⟨u,xs,ra,_,l,_⟩ := a.execute ea
  obtain ⟨v,ys,rb,_,r,_⟩ := b.execute eb
  have eq := Trace.public same a.ready b.ready a.code.ready.worker_view b.code.ready.worker_view l r
  rw [← eq] at rb
  exact ⟨u,v,xs,_,⟨ra,rfl⟩,⟨rb,rfl⟩⟩

namespace bls_expand_message_xmd

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_wrapper timing_wrapper (fun _ _ => 1) (fun run => run.1)

end bls_expand_message_xmd

#print axioms Call.ready
#print axioms Call.execute
#print axioms complete_wrapper
#print axioms timing_wrapper
#print axioms bls_expand_message_xmd.equal

end Crypto.BlsExpandMessageXmd.ARM64
