import Proofs.BlsFp12CyclotomicSquare.X86Code
import Proofs.X86_64.FieldReplay
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.P256.ModAdd.X86_64 (checkFragment)
open Crypto.HMACSHA256.X86_64 (returnCode)

def stages := plan.zip x86CallOffsets

def argumentBytes (site : Site) : Nat := ((arguments site).map Instr.len).sum

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 1204
  | (site, offset) :: tail =>
    (start + argumentBytes site == offset) &&
      checkFragment x86Instructions start (arguments site) &&
      (decide (decodeAt Crypto.P256.ModAdd.X86_64.decodeChunk x86Instructions offset = some (call site offset))) &&
      checkStages (offset + 5) tail

set_option maxRecDepth 18000 in
theorem fragments :
    checkFragment x86Instructions 0 capture = true ∧
    checkStages 23 stages = true ∧
    checkFragment x86Instructions 1204 (returnCode 776#64 7) = true := by
  decide +kernel

def callee (site : Site) (base : Val) := base + BitVec.ofInt 64 (site.operation.callee.x86Delta)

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
  have target : s.rip + 5#64 + BitVec.ofInt 64 (site.operation.callee.x86Delta - offset - 5) =
      callee site base := by
    rw [pc, callee]
    simp only [BitVec.add_assoc]
    rw [← BitVec.ofInt_natCast]
    change base + (BitVec.ofInt 64 (offset : Int) + (BitVec.ofInt 64 5 +
      BitVec.ofInt 64 (site.operation.callee.x86Delta - ↑offset - 5))) = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume offset base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical
    (s.rip + 5#64 + BitVec.ofInt 64 (site.operation.callee.x86Delta - offset - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ live canonicalTarget, callState, target, back]
  rfl

end Crypto.BlsFp12CyclotomicSquare.X86_64
