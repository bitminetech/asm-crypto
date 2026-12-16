import Proofs.KzgQuotientInDomain.RISCVDomainImage

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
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

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c : Context} {s : CPU}
open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table scope)

theorem Dispatched.qualified (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.RISCV64.Invocation c.domain s := by
  have bytes := h.bytes im
  exact {
    pc := h.pc
    wrapperAlign := im.layout.wrapperAlign
    enoughStack := h.space.1
    stackAlign := h.space.2
    returnAlign := by rw [h.ret]; exact im.resume
    tableAlign := by rw [h.first];exact h.active.ready.layout.aligned.2.2.2.1
    rootsAlign := im.layout.rootsAlign
    inputAlign := im.layout.inputAlign
    orderAlign := im.layout.orderAlign
    strideAlign := im.layout.strideAlign
    rootOrder := bytes.rootOrder
    reverseOrder := bytes.reverseOrder
    reverseStride := bytes.reverseStride
    tableValid := by rw [h.table_eq];exact h.active.ready.layout.valid.roots
    codeValid := im.layout.codeValid
    reversalValid := im.layout.reversalValid
    rootCodeValid := im.layout.rootCodeValid
    poolValid := by rw [constants_eq];exact im.layout.poolValid
    stackTable := h.apart
    stackFixed := by rw [fixed_eq];exact fun p hp hit => im.staticStack p hit (h.frame_in p hp)
    tableFixed := by rw [fixed_eq];exact fun p hp hit => im.staticWork p hit (h.table_in p hp)
    stackRead := fun p hp => h.active.ready.read p (.inr (h.frame_in p hp))
    stackWrite := fun p hp => h.active.ready.write p (.inl (h.frame_in p hp))
    tableRead := fun p hp => h.active.ready.read p (.inl (.inr (h.table_in p hp)))
    tableWrite := fun p hp => h.active.ready.write p (.inr (h.table_in p hp))
    poolRead := by
      rw [constants_eq]
      exact fun r hr p hp => Inversion.preserveRead h.path p (im.poolRead r hr p hp)
    wrapperBytes := bytes.wrapperBytes
    reversalBytes := bytes.reversalBytes
    rootsBytes := bytes.rootsBytes
    wrapperExec := (BatchInverse.exec_of_perm h.path.keeps_permissions _ _).trans im.wrapperExec
    reversalExec := (BatchInverse.exec_of_perm h.path.keeps_permissions _ _).trans im.reversalExec
    rootExec := fun r => (BatchInverse.exec_of_perm h.path.keeps_permissions _ _).trans (im.rootExec r)
    exponentBytes := bytes.exponentBytes
    tableOne := bytes.tableOne
    powerOne := bytes.powerOne
    radix := bytes.radix
    modulus := bytes.modulus
    inverse := bytes.inverse
  }

def Dispatched.call (h : Dispatched c s) (im : DomainImage c) : Crypto.Kzg.Domain.Qualified.RISCV64.Call c.domain :=
  ⟨s,h.qualified im⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
