import Proofs.Secp256k1ModPow.ARMExecution

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags checkPublicTransfer public_transfer)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (localInstruction local_running_before)
open Crypto.ChaCha20.ARM64 (execute)

abbrev RegisterSet := List (BitVec 5)
abbrev PublicFlow := List (Arm64.Instr × RegisterSet)

def operations (steps : PublicFlow) : List Arm64.Instr := steps.map Prod.fst

def fixedRegisters (regs : RegisterSet) (code : List Arm64.Instr) : PublicFlow :=
  code.map (fun op => (op, regs))

def finalRegisters (initial : RegisterSet) : PublicFlow → RegisterSet
  | [] => initial
  | (_, output) :: rest => finalRegisters output rest

def checkedFlow (input : RegisterSet) : PublicFlow → Bool
  | [] => true
  | (op, output) :: rest =>
    localInstruction op && checkPublicTransfer input output op (needsFlags (operations rest)) &&
      checkedFlow output rest

private theorem running_of_flow (plan : PublicFlow) (input : RegisterSet) (s : Arm64.State)
    (checked : checkedFlow input plan = true) (live : (runDecoded (operations plan) s).status = .Running) :
    s.status = .Running := by
  induction plan generalizing input s with
  | nil => exact live
  | cons head rest ih =>
    rcases head with ⟨op, output⟩
    simp only [checkedFlow, Bool.and_eq_true] at checked
    exact local_running_before op checked.1.1 s (ih output (execute op s) checked.2 live)

set_option maxRecDepth 12000 in
theorem paired_flow (plan : PublicFlow) {input : RegisterSet} {s t : Arm64.State}
    (same : PublicRegisters input s t) (flags : needsFlags (operations plan) = true → s.pstate = t.pstate)
    (checked : checkedFlow input plan = true)
    (liveS : (runDecoded (operations plan) s).status = .Running)
    (liveT : (runDecoded (operations plan) t).status = .Running) :
    decodedEvents (operations plan) s = decodedEvents (operations plan) t ∧
      PublicRegisters (finalRegisters input plan) (runDecoded (operations plan) s) (runDecoded (operations plan) t) := by
  induction plan generalizing input s t with
  | nil => exact ⟨rfl, same⟩
  | cons head rest ih =>
    rcases head with ⟨op, output⟩
    simp only [checkedFlow, Bool.and_eq_true] at checked
    obtain ⟨obs, next, flagsAfter⟩ :=
      public_transfer (i := op) (tail := operations rest) same flags checked.1.2
        (running_of_flow rest output (execute op s) checked.2 liveS)
        (running_of_flow rest output (execute op t) checked.2 liveT)
    obtain ⟨traceTail, final⟩ := ih next flagsAfter checked.2 liveS liveT
    exact ⟨congrArg₂ List.cons obs traceTail, final⟩

end Crypto.Secp256k1.ModPow.ARM64
