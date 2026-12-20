import Proofs.KzgVerifyBlobKzgProof.ARMParseCall
import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Crypto.Kzg.BlobToPoly.ARM64 (BlobVerifierSite Invocation SamePublic serial_pair SerialResult inputs)

variable (p : Entry l v base a) (h : Launched l v base fast a s .parse) (site : BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) s)


open Crypto.Kzg.BlobToPoly.ARM64 (blob_output outputArea frameArea)
open Crypto.HMACSHA256 (stackRegion)

structure AfterParse (l : Layout) (v : Input) (base : Address) (fast : Bool) (a t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (Wrapper.returnPC .parse)
  regs : Registers l (stack a) t false
  step : Progress l v fast a t
  commitment : Commitment l v (memory t)
  result : ParseResult l v (memory t) (t.readReg64 .x0)

variable {events : List InstructionObservation}

theorem parse_regs (run : SerialResult (parseCall p h site) t events) :
    Registers l (stack a) t false := by
  have sp : t.sp = (stack a).body := by
    exact run.abi.stack.trans (h.sp.trans (BitVec.sub_zero _))
  exact ⟨sp,(congrFun run.abi.nonvolatile 1).trans h.settings,(congrFun run.abi.nonvolatile 2).trans h.blob,
    (congrFun run.abi.nonvolatile 3).trans h.commitment,(congrFun run.abi.nonvolatile 4).trans h.proof,(congrFun run.abi.nonvolatile 6).trans h.valid,
    ⟨(congrFun run.abi.nonvolatile 8).trans h.area,(congrFun run.abi.nonvolatile 7).trans h.poly⟩,run.live⟩

theorem parse_back (run : SerialResult (parseCall p h site) t events) :
    AfterParse l v base fast a t := by
  have target : outputArea s 4096 = l.poly := blob_output h.actual.2.2
  have frame : Nested l (stack a) 224 l.poly (memory s) (memory t) := by
    refine ⟨by change 224 ≤ 3952;decide,⟨funext run.path.keeps_permissions,Crypto.Kzg.Challenge.ARM64.linked_readable run.path⟩,?_⟩
    intro x st _ outside
    have eq : frameArea s = stackRegion (stack a).child 224 := by
      unfold frameArea
      rw [h.sp]

    rw [← eq] at st
    rw [← target] at outside
    exact run.output.frame x st outside
  obtain ⟨trail,saved,commitment⟩ := frame.parsed p.inputs ⟨p.inputs.valid,h.step.room⟩ h.step.trail h.ready
  exact ⟨run.returned.trans h.link,parse_regs p h site run,⟨h.step.room,trail,h.step.saved.trans saved,
    h.step.fixed.trans ⟨congrFun run.abi.nonvolatile 0,BlsXmd.ARM64.vector_registers run.abi.vectors,
      fun _ => run.abi.vectors,run.abi.fpsr,run.abi.threadPointer⟩⟩,
    commitment,run.parsed (parse_inputs p h site) target⟩

#print axioms parse_regs
#print axioms parse_back

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
