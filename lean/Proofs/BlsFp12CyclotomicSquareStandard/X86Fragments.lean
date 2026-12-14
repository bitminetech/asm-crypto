import Proofs.BlsFp12CyclotomicSquareStandard.X86Code
import Proofs.X86_64.FieldReplay
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.P256.ModAdd.X86_64 (checkFragment)
open Crypto.HMACSHA256.X86_64 (returnCode)

def argumentBytes (site : Site) (offset : Nat) : Nat := ((arguments site offset).map Instr.len).sum

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 1111
  | (site, offset) :: tail =>
    (start + argumentBytes site offset == offset) &&
      checkFragment selectedInstructions start (arguments site offset) &&
      (decide (decodeAt Crypto.P256.ModAdd.X86_64.decodeChunk selectedInstructions offset = some (call site offset))) &&
      checkStages (offset + 5) tail

set_option maxRecDepth 36000 in
theorem fragments :
    checkFragment selectedInstructions 0 enter = true ∧
    checkStages 30 stages = true ∧
    checkFragment selectedInstructions 1111 leave = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

def callee (site : Site) (base : Val) := base + BitVec.ofInt 64 (site.operation.x86Delta hasADX)

def resume (offset : Nat) (base : Val) := base + BitVec.ofNat 64 (offset + 5)

def callState (site : Site) (offset : Nat) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume offset base)
    rip := callee site base}

theorem call_effect (site : Site) (offset : Nat) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (valid : canonical (callee site base) = true) :
    step (call site offset) s = callState site offset base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 ((site.operation.x86Delta hasADX) - offset - 5) =
      callee site base := by
    rw [pc, callee]
    simp only [BitVec.add_assoc]
    rw [← BitVec.ofInt_natCast]
    change base + (BitVec.ofInt 64 (offset : Int) + (BitVec.ofInt 64 5 +
      BitVec.ofInt 64 ((site.operation.x86Delta hasADX) - ↑offset - 5))) = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume offset base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical
    (s.rip + 5#64 + BitVec.ofInt 64 ((site.operation.x86Delta hasADX) - offset - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ live canonicalTarget, callState, target, back]
  rfl

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
