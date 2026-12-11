import Proofs.BlsG1InSubgroup.RISCVFieldStep
import Proofs.BlsG1InSubgroup.RISCVCodeFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU BorrowAgreement MemorySchedule)
open Crypto.ARM64.Imported (canRead_cells_eq canWrite_cells_eq caller_region_contains_offset)
open Crypto.RISCV64.SailPort (ScheduledCode)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (Fp)

theorem FieldCallerMemory.transport {base : Addr} {initial s t : CPU}
    (caller : FieldCallerMemory base initial s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (read : ∀ p, (scopeAt base initial).protected p → s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack initial).Contains p → s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true) :
    FieldCallerMemory base initial t where
  stackPosition := stack.trans caller.stackPosition
  originalPointPointer := point.trans caller.originalPointPointer
  stackAligned := caller.stackAligned
  pointAligned := caller.pointAligned
  stackValid := caller.stackValid
  pointValid := caller.pointValid
  betaValid := caller.betaValid
  pointApart := caller.pointApart
  betaApart := caller.betaApart
  stackRead p h := read p (.inr (.inl h)) (caller.stackRead p h)
  stackWrite p h := write p h (caller.stackWrite p h)
  pointRead p h := read p (.inl (.inr (.inr (.inr (.inl h))))) (caller.pointRead p h)
  betaRead p h := read p (.inl (.inr (.inr (.inl h)))) (caller.betaRead p h)

theorem FieldCallerMemory.mark {base : Addr} {initial s t : CPU}
    (caller : FieldCallerMemory base initial s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (agree : ∀ p, (scopeAt base initial).protected p → s.mem.cells p = t.mem.cells p) :
    FieldCallerMemory base initial t := by
  refine caller.transport stack point (fun p h => ?_) (fun p h => ?_)
  · rw [← canRead_cells_eq s.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agree p h)]
    exact id
  · rw [← canWrite_cells_eq s.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agree p (.inr (.inl h)))]
    exact id

theorem FieldStep.caller {base : Addr} {i : Fin 10} {original s t : CPU} {answer : Fp}
    (step : FieldStep base i original s t answer)
    (caller : FieldCallerMemory base original s)
    (read : ∀ p, (scopeAt base original).protected p → s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack original).Contains p → s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true) :
    FieldCallerMemory base original t :=
  caller.transport (step.returnState.retained _ (by decide)) (step.returnState.retained _ (by decide)) read write

theorem code_from_frame {base codeBase : Addr} {original s t : CPU}
    {chunks : List (Array UInt8)}
    {env : MemorySchedule (scopeAt base original).protected}
    (frame : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
      t.mem.cells p = s.mem.cells p)
    (image : ScheduledCode env chunks codeBase s)
    (valid : (⟨codeBase,byteLength chunks + 2⟩ : Region).Valid)
    (padding : ∀ j, byteLength chunks ≤ j → j < byteLength chunks + 2 →
      (scopeAt base original).protected (codeBase + BitVec.ofNat 64 j))
    (outside : (fullStack original).Disjoint (⟨codeBase,byteLength chunks + 2⟩ : Region)) :
    ScheduledCode env chunks codeBase t := by
  apply code_after_child image
  intro j hj
  apply frame
  · by_cases body : j < byteLength chunks
    · exact image.held j body
    · exact padding j (by omega) hj
  · intro hit
    exact outside _ ⟨hit, caller_region_contains_offset _ valid j hj⟩

theorem FieldStep.caller_of_agreement {base : Addr} {i : Fin 10}
    {original s shadow t : CPU} {answer : Fp}
    (step : FieldStep base i original s t answer)
    (caller : FieldCallerMemory base original s)
    (agreed : BorrowAgreement (scopeAt base original).protected shadow t)
    (grants : ∀ p, shadow.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → shadow.mem.canRead p 1 = true)) :
    FieldCallerMemory base original t := by
  apply step.caller caller
  · intro p held read
    rw [← canRead_cells_eq shadow.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agreed.memory p held)]
    exact (grants p).2 read
  · intro p held write
    rw [← canWrite_cells_eq shadow.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agreed.memory p (.inr (.inl held))), (grants p).1]
    exact write

namespace Product

theorem caller_after_retirement {base : Addr} {i : Fin 10} {original s t : CPU} {answer : Fp}
    (step : FieldStep base i original s t answer)
    (caller : FieldCallerMemory base original s)
    (pc : s.pc = base + (fieldSite i).offset)
    (agreed : BorrowAgreement (scopeAt base original).protected
      (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode
        (Crypto.AES128CTR.RISCV64.runDecoded (fieldLaunch i) s)) t) :
    FieldCallerMemory base original t := by
  apply step.caller_of_agreement caller agreed
  intro p
  have entry := field_entry i base s pc
  simpa only [entry.memory] using
    Crypto.Poly1305.RISCV64.execute_grants Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode
      (Crypto.AES128CTR.RISCV64.runDecoded (fieldLaunch i) s) p 1

#print axioms caller_after_retirement

end Product

namespace Sum

open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.P256.ModAdd.RISCV64 (execute)
open Crypto.BlsFpAdd.RISCV64.Standard (fullCode)

private theorem keeps_grants (ops : List Op) (s : CPU) (p : Addr) :
    (execute ops s).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (execute ops s).mem.canRead p 1 = true) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,id⟩
  | cons op rest ih =>
    change (execute rest (op.step s)).mem.canWrite p 1 = _ ∧ _
    have prior := ih (op.step s)
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
      (fun p => p.w && !p.x) p 1
    exact ⟨prior.1.trans same, fun read => prior.2 (op.keeps_read s p 1 read)⟩

theorem caller_after_retirement {base : Addr} {i : Fin 10} {original s t : CPU} {answer : Fp}
    (step : FieldStep base i original s t answer)
    (caller : FieldCallerMemory base original s)
    (pc : s.pc = base + (fieldSite i).offset)
    (agreed : BorrowAgreement (scopeAt base original).protected
      (execute fullCode (runDecoded (fieldLaunch i) s)) t) :
    FieldCallerMemory base original t := by
  apply step.caller_of_agreement caller agreed
  intro p
  have entry := field_entry i base s pc
  simpa only [entry.memory] using keeps_grants fullCode (runDecoded (fieldLaunch i) s) p

#print axioms caller_after_retirement

end Sum

#print axioms FieldCallerMemory.mark
#print axioms FieldStep.caller

end Crypto.BlsG1InSubgroup.RISCV64
