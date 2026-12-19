import Proofs.BlsMillerLoop.X86ScanAll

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
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)

def passStart (add : Bool) : Nat := if add then 1184 else 1079
def restart (s : X86.Cpu) := execute beginPass s
def restartEvents (s : X86.Cpu) := observations beginPass s

theorem restart_checked (add : Bool) :
    scalarCheck (passStart add) beginPass = true := by
  cases add <;> decide +kernel

theorem restart_length (s : X86.Cpu) : (restartEvents s).length = 2 := rfl

structure Restart (b : Buffers) (s t : X86.Cpu) : Prop where
  regs : InPass s t
  row : OnRow b 0 t
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 7#64
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .r12)
  live : t.ms = none

private theorem moved (s : Cpu) (d a : GPR) (live : s.ms = none) :
    X86.step (move d a) s = {s with regs := s.regs.set d (s.regs.get a), rip := s.rip + 3#64} :=
  Crypto.BlsFp2Neg.X86_64.move_effect s d a live

theorem restart_shape (live : s.ms = none) :
    restart s = {s with regs := s.regs.set .r15 (s.regs.get .rbp), rip := s.rip + 7#64, mem := s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .r12)} := by
  simp only [restart,beginPass,execute,List.foldl_cons,List.foldl_nil]
  rw [moved _ _ _ live,saveWord,step_mov_mem_reg .q _ .r12 (by exact live) rfl]
  simp (config := {decide := true}) [Cpu.getReg,fromReg,Ea.addr,Ea.offset,
    Regs.get_set_ne,BitVec.add_assoc,live]

theorem Restart.write (h : Restart b s t) (top : s.regs.get .rsp = k.body)
    (fits : k.fits) (room : 8 ≤ k.own) (size : k.link = 8) :
    CounterWrite k (memory s) (memory t) := by
  intro p away
  unfold memory
  rw [h.mem,byteView_write64,top]
  apply write64_cells_outside
  have valid := Stack.counter_valid fits (by omega)
  have far := caller_outside_delta _ valid p away
  simp only [Stack.counterArea,size] at far
  exact far

theorem restart_effect (a : Arguments b s) (live : s.ms = none) :
    Restart b s (restart s) := by
  obtain ⟨_,pairs,size⟩ := a
  rw [restart_shape live]
  refine ⟨?_,⟨?_,?_⟩,?_,rfl,rfl,live⟩
  all_goals first | apply InPass.mk | skip
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,remaining,counter,
    readSize_writeSize_q,pairs,size,Buffers.row,addr]

#print axioms restart_checked
#print axioms restart_length
#print axioms restart_shape
#print axioms Restart.write
#print axioms restart_effect

end Crypto.BlsMillerLoop.X86_64
