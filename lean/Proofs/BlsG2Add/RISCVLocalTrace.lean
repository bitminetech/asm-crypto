import Proofs.BlsG2Add.RISCVCore
import Proofs.BlsG2Add.RISCVSelected
import Proofs.BlsG2Add.RISCVIdentityBoth
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow execute)
open Crypto.AES128CTR.RISCV64 (Op publicPath public_fragment observations linear_run_pc runDecoded run_core)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents testCycle)

theorem flow_subset {s t : CPU} {all part : List Reg} (h : PublicFlow all s t)
    (inside : ∀ r ∈ part, r ∈ all) : PublicFlow part s t :=
  ⟨h.pc,fun r present => h.regs r (inside r present)⟩

theorem execute_public {ops : List Crypto.Poly1305.RISCV64.Op} {before after : List Reg}
    {s t : CPU} (cert : (publicPath (aesOps ops) before).any (fun known => after.all known.contains) = true)
    (same : PublicFlow before s t) :
    observations (aesOps ops) s = observations (aesOps ops) t ∧
      PublicFlow after (execute ops s) (execute ops t) := by
  rw [← run_core ops s,← run_core ops t]
  exact public_fragment cert same

theorem loop_public {ops : List Crypto.Poly1305.RISCV64.Op} {regs : List Reg}
    (cert : (publicPath (aesOps ops) regs).any (fun known => regs.all known.contains) = true)
    {s t : CPU} (same : PublicFlow regs s t) (n : Nat) :
    loopEvents ops s n = loopEvents ops t n ∧ PublicFlow regs (loop ops n s) (loop ops n t) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have step := execute_public cert ih.2
    exact ⟨congrArg₂ List.append ih.1 step.1,step.2⟩

def callerPublic : List Reg := [0,2,9,18,19]
def comparePublicRegs : List Reg := [0,2,9,18,19,29,30,7]
def identityPublicRegs : List Reg := [0,2,9,18,19,29,7]
def zeroPublicRegs : List Reg := [0,2,9,18,19,24,30,7]
def fillPublicRegs : List Reg := [0,2,9,18,19,24,14,15,12]
def selectPublicRegs : List Reg := [0,2,9,18,19,24,29,28,30]

theorem compare_public (s t : CPU) (same : PublicFlow callerPublic s t) {left right : Crypto.RISCV64.Addr} {d : Reg}
    (init : (publicPath (aesOps (compareSetup left right)) callerPublic).any
      (fun known => comparePublicRegs.all known.contains) = true)
    (last : (publicPath (masked d) comparePublicRegs).any (fun known => callerPublic.all known.contains) = true) :
    compareEvents s left right d = compareEvents t left right d ∧
      PublicFlow callerPublic (assembledComparison s left right d) (assembledComparison t left right d) := by
  have head := execute_public init same
  have loops := loop_public (ops := compareCycle) (by decide +kernel) head.2 12
  have tail := public_fragment last loops.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append head.1 loops.1) tail.1,tail.2⟩

theorem identity_public (s t : CPU) (same : PublicFlow callerPublic s t) {src d : Reg}
    (init : (publicPath (aesOps (testSetup src)) callerPublic).any
      (fun known => identityPublicRegs.all known.contains) = true)
    (last : (publicPath (masked d) identityPublicRegs).any (fun known => callerPublic.all known.contains) = true) :
    identityEvents s src d = identityEvents t src d ∧
      PublicFlow callerPublic (identityDone s src d) (identityDone t src d) := by
  have head := execute_public init same
  have loops := loop_public (ops := testCycle) (by decide +kernel) head.2 12
  have tail := public_fragment last loops.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append head.1 loops.1) tail.1,tail.2⟩

theorem fill_public {s t : CPU} (same : PublicFlow callerPublic s t) :
    fillEvents s = fillEvents t ∧ PublicFlow selectPublicRegs (preparedSelection s) (preparedSelection t) := by
  have zero : observations zeroSetup s = observations zeroSetup t ∧
      PublicFlow zeroPublicRegs (initializedZero s) (initializedZero t) :=
    public_fragment (by decide +kernel) same
  have zeroLoop := loop_public (ops := zeroCycle) (by decide +kernel) zero.2 36
  have one : observations (aesOps oneSetup) (zeroFilled s) = observations (aesOps oneSetup) (zeroFilled t) ∧
      PublicFlow fillPublicRegs (initializedOne (zeroFilled s)) (initializedOne (zeroFilled t)) :=
    execute_public (by decide +kernel) zeroLoop.2
  have oneLoop := loop_public (ops := oneCycle) (by decide +kernel) one.2 6
  have final : observations (aesOps selectionSetup) (copyFilled s) = observations (aesOps selectionSetup) (copyFilled t) ∧
      PublicFlow selectPublicRegs (preparedSelection s) (preparedSelection t) :=
    execute_public (by decide +kernel) oneLoop.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append zero.1 zeroLoop.1) one.1) oneLoop.1) final.1,final.2⟩

theorem select_public {s t : CPU} (same : PublicFlow selectPublicRegs s t) :
    loopEvents selectCycle s 36 = loopEvents selectCycle t 36 ∧
    PublicFlow selectPublicRegs (selectedCPU s) (selectedCPU t) :=
  loop_public (by decide +kernel) same 36

theorem return_public {s t : CPU} (same : PublicFlow selectPublicRegs s t) :
    observations (aesOps release) s = observations (aesOps release) t := by
  let head := (aesOps release).take 15
  let last := Op.core (Crypto.Poly1305.RISCV64.scalar .ret 2)
  have code : aesOps release = head ++ [last] := by decide +kernel
  rw [code]
  exact Crypto.AES128CTR.RISCV64.public_final_fetch (by decide +kernel) same (fun _ => rfl)

end Crypto.BlsG2Add.RISCV64
