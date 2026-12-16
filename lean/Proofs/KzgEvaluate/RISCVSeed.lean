import Proofs.KzgEvaluate.Search
import Proofs.KzgEvaluate.RISCVDomainResult

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}

open Crypto.Kzg.QuotientInDomain (Generated)
def scanAt : Nat := 60

structure ScanSeed (c : Context) (s : CPU) : Prop where
  atStart : AtIndex c s 0 scanAt
  shared : ∀ q, c.req.shared q → (view s).cells q = (view c.entry).cells q
  roots : Generated c.req.roots (view s)
  valid : c.req.Canonical (view c.entry)

structure Inputs (c : Context) : Prop where
  valid : c.req.Canonical (view c.entry)

def seeded (s : CPU) := execute start s
def seedEvents (s : CPU) := observations start s

theorem ReturnedDomain.registers (h : ReturnedDomain c s) : Registers c.entry (seeded s) := by
  have r := h.regs
  unfold seeded
  rw [start_effect]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := r
  constructor <;> simp (config := {decide := true}) [CPU.advance,CPU.reg,CPU.put] at * <;> assumption

theorem ReturnedDomain.begin (h : ReturnedDomain c s) (i : Inputs c) :
    c.Path s (seedEvents s) (seeded s) ∧ ScanSeed c (seeded s) := by
  have a := h.active.ready
  have l := a.layout
  have regs := h.registers

  have path : c.Path s (seedEvents s) (seeded s) :=
    embed_main (fragment_replay (fragment _ _ _ fragments.startOK) h.pc a.main a.exec ⟨rfl,trivial⟩)

  have eq : (seeded s).mem = s.mem := by rw [seeded,start_effect];rfl
  have mem : view (seeded s) = view s := eq
  have active := h.active.same path eq
  refine ⟨path,⟨⟨active,regs⟩,?_,?_⟩,?_,?_,i.valid⟩
  · rw [seeded,start_effect]
    change s.pc + 2#64 = _
    rw [h.pc,Context.resumePC,BitVec.add_assoc]
    rfl
  · rw [seeded,start_effect];simp (config := {decide := true}) [CPU.advance,CPU.reg,CPU.put]
  · rw [mem];exact h.shared
  · rw [mem];exact h.generated

end Crypto.Kzg.Evaluate.RISCV64
