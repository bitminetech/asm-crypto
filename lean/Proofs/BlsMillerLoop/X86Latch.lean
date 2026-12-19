import Proofs.BlsMillerLoop.X86RoundBody

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def resumePC (i : Nat) : Nat := if i = 0 then 1285 else 1038

structure Latched (base : Word) (i : Nat) (s t : X86.Cpu) : Prop where
  regs : Fixed s t
  idx : i ≠ 0 → Index (i-1) t
  pc : t.rip = base + BitVec.ofNat 64 (resumePC i)
  stack : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  live : t.ms = none

theorem previous (ne : i ≠ 0) : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i-1) := by
  cases i
  · contradiction
  · rw [Nat.succ_sub_one,BitVec.ofNat_add,BitVec.add_sub_cancel]

open Crypto.KzgBitReversal.X86_64 (immediate)
def nextBit (s : Cpu) := execute latch s
def latchEvents (s : Cpu) := observations latch s

theorem latch_checked : scalarCheck 1275 latch = true := by decide +kernel

theorem decrement_effect (s : Cpu) (live : s.ms = none) :
    X86.step (immediate .sub .r14 1#64) s =
      {s with regs := s.regs.set .r14 (s.regs.get .r14 - 1#64),
              flags := Flags.sub .q (s.regs.get .r14) 1#64 s.flags, rip := s.rip + 4#64} := by
  simp [immediate, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Flags.subResult, Value.trunc_q]

private theorem latch_sign :
    ∀ i : Fin 64, Value.msb .q (BitVec.ofNat 64 i.val - 1#64) = decide (i.val = 0) := by
  decide +kernel

theorem latch_effect {base : Word} (p : s.rip = base + 1275#64) (idx : Index i s) (hi : i ≤ 62)
    (live : s.ms = none) (safe : canonical (base + 1038#64) = true) :
    Latched base i s (nextBit s) := by
  let u := X86.step (immediate .sub .r14 1#64) s
  have shape := decrement_effect s live
  have sign : u.flags.sf = decide (i = 0) := by
    unfold u;rw [shape]
    change (Flags.sub .q (s.regs.get .r14) 1#64 s.flags).sf = _
    rw [idx.idx]
    simpa [Flags.sub,Flags.fromResult,Flags.subResult,Value.trunc_q] using latch_sign ⟨i,by omega⟩
  have ok : u.ms = none := by unfold u;rw [shape];exact live
  have jump : canonical (u.rip + BitVec.ofNat 64 6 + (-247#64)) = true := by
    unfold u;rw [shape];simp [p,BitVec.add_assoc,safe]
  change Latched base i s (X86.step ⟨.jcc .ns (-247#64),6⟩ u)
  rw [step_jcc _ _ ok (fun _ => jump)]
  refine ⟨?_,fun ne => ⟨?_⟩,?_,?_,?_,?_⟩
  all_goals first | apply Fixed.mk | skip
  all_goals simp only [Cc.eval,sign]
  all_goals simp (config := {decide := true}) [u,shape,Regs.get_set_ne,idx.idx,live,p,BitVec.add_assoc,resumePC]
  all_goals first | exact previous ne | by_cases h : i = 0 <;> simp [h]

#print axioms previous
#print axioms latch_checked
#print axioms decrement_effect
#print axioms latch_effect

end Crypto.BlsMillerLoop.X86_64
