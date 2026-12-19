import Proofs.BlsMillerLoop.X86StartBits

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


def squareTest : Instr := Crypto.KzgBitReversal.X86_64.immediate .cmp .r14 62#64
def squareSkip : Instr := ⟨.jcc .e 35#64,2⟩
def squareNext (i : Nat) := if i = 62 then 1079 else 1044
def squareGate (s : X86.Cpu) := execute [squareTest,squareSkip] s
def gateEvents (s : X86.Cpu) := observations [squareTest,squareSkip] s

theorem gate_checked :
    scalarCheck 1038 [squareTest,squareSkip] = true := by
  decide +kernel

theorem gate_length (s : X86.Cpu) : (gateEvents s).length = 2 := rfl

structure Gate (base : Word) (i : Nat) (s t : X86.Cpu) : Prop where
  kept : Carried s t
  stack : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  pc : t.rip = base + BitVec.ofNat 64 (squareNext i)
  live : t.ms = none


theorem gate_condition : ∀ i : Fin 63, (Flags.sub .q (BitVec.ofNat 64 i.val) 62#64 default).zf =
    decide (i.val = 62) := by decide +kernel

theorem gate_effect {s : X86.Cpu} {base : Word} {i : Nat}
    (pc : s.rip = base + 1038#64) (idx : Index i s) (hi : i ≤ 62) (live : s.ms = none)
    (safe : canonical (base + 1079#64) = true) :
    Gate base i s (squareGate s) := by
  let t := X86.step squareTest s
  have eq : t = {s with flags := Flags.sub .q (s.regs.get .r14) 62#64 s.flags, rip := s.rip + 4#64} := by
    simpa [t,squareTest,Crypto.KzgBitReversal.X86_64.immediate,Cpu.getReg] using
      step_cmp_reg_imm (len := 4) .q .r14 62#64 live
  have h : t.flags.zf = decide (i = 62) := by
    rw [eq]
    change (Flags.sub .q (s.regs.get .r14) 62#64 s.flags).zf = _
    rw [idx.idx]
    exact gate_condition ⟨i,by omega⟩
  have ok : t.ms = none := by rw [eq];exact live
  have target : t.rip + 2#64 + 35#64 = base + 1079#64 := by
    simp only [eq,pc,BitVec.add_assoc]
    rfl
  change Gate base i s (X86.step ⟨.jcc .e 35#64,2⟩ t)
  rw [step_jcc _ _ ok (fun _ => by rw [target];exact safe)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq];constructor <;> rfl
  · rw [eq]
  · rw [eq]
  · simp only [Cc.eval,h]
    simp only [eq,pc,squareNext,BitVec.add_assoc]
    by_cases first : i = 62 <;> simp [first]
  · exact ok

#print axioms gate_checked
#print axioms gate_length
#print axioms gate_condition
#print axioms gate_effect

end Crypto.BlsMillerLoop.X86_64
