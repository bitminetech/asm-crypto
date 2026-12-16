import Proofs.KzgEvaluate.Search
import Proofs.KzgEvaluate.ARMDomainResult

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

open Crypto.ARM64.Imported (runDecoded)
variable {c d : Context} {s t u v : State}

open Crypto.Kzg.QuotientInDomain (Generated)
def scanAt : Nat := 68

structure ScanSeed (c : Context) (s : State) : Prop where
  atStart : AtIndex c s 0 scanAt
  shared : ∀ q, c.req.shared q → (view s).cells q = (view c.entry).cells q
  roots : Generated c.req.roots (view s)
  valid : c.req.Canonical (view c.entry)

structure Inputs (c : Context) : Prop where
  valid : c.req.Canonical (view c.entry)
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)

def seeded (s : State) := runDecoded start s
def seedEvents (s : State) := decodedEvents start s

theorem ReturnedDomain.registers (h : ReturnedDomain c s) : Registers c.entry (seeded s) := by
  have r := h.regs
  unfold seeded
  rw [start_effect]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := r
  constructor <;> simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write] at * <;> assumption

theorem ReturnedDomain.begin (h : ReturnedDomain c s) (i : Inputs c) :
    c.Path s (seedEvents s) (seeded s) ∧ ScanSeed c (seeded s) := by
  have a := h.active.ready
  have l := a.layout
  have regs := h.registers

  have live : (seeded s).status = .Running := by rw [seeded,start_effect];exact h.live
  have path : c.Path s (seedEvents s) (seeded s) := segment fragments.startOK h.pc a.code live

  have eq : (seeded s).mem = s.mem := by rw [seeded,start_effect];rfl
  have mem : view (seeded s) = view s := eq
  have active := h.active.same path eq
  refine ⟨path,⟨⟨active,regs,live,i.mulCode⟩,?_,?_⟩,?_,?_,i.valid⟩
  · rw [seeded,start_effect]
    change s.pc + 4#64 = _
    rw [h.pc,Context.resumePC,BitVec.add_assoc]
    rfl
  · rw [seeded,start_effect];rfl
  · rw [mem];exact h.shared
  · rw [mem];exact h.generated

end Crypto.Kzg.Evaluate.ARM64
