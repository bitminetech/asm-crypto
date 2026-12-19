import Proofs.BlsMillerLoop.X86DoublingPass
import Proofs.BlsMillerLoop.X86Control
import Proofs.BlsFp12CyclotomicPow.X86BitTest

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

def paramOps : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := BitVec.ofInt 64 (x86XDelta-1174)}),7⟩,
   ⟨.mov .d (.reg .rcx) (.reg .r14),3⟩]

def loadParam (s : Cpu) := execute paramOps s
def loadTrace (s : Cpu) := observations paramOps s

theorem param_checked : scalarCheck 1167 paramOps = true := by decide +kernel

theorem load_param (base : Word) (pos : s.rip = base + 1167#64) (live : s.ms = none)
    (idx : Index i s) (hi : i ≤ 62) (value : s.mem.readSize .q (xAddr base) = parameter) :
    loadParam s = {s with
      regs := (s.regs.set .rax parameter).set .rcx (BitVec.ofNat 64 i)
      rip := base + 1177#64} := by
  have atX : base + (1174#64 + BitVec.ofInt 64 (x86XDelta - 1174)) = xAddr base := rfl
  let mid := {s with regs := s.regs.set .rax parameter, rip := base + 1174#64}
  have first : X86.step ⟨.mov .q (.reg .rax)
      (.mem {ripRel := true,disp := BitVec.ofInt 64 (x86XDelta-1174)}),7⟩ s = mid := by
    rw [step_mov_reg_mem .q .rax _ live rfl]
    simp [mid,live,Ea.addr,Ea.offset,pos,BitVec.add_assoc,atX,value]
  simp only [loadParam,paramOps,execute,List.foldl_cons,List.foldl_nil,first]
  have ready : mid.ms = none := live
  have unchanged : mid.regs.get .r14 = BitVec.ofNat 64 i := by
    simpa (config := {decide := true}) [mid, Regs.get_set_ne] using idx.idx
  simp [X86.step, Cpu.stopped, ready, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, unchanged]
  have masked : BitVec.ofNat 64 i &&& Size.d.mask &&& Size.d.mask = BitVec.ofNat 64 i := by
    rw [BitVec.and_assoc, BitVec.and_self]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (BitVec.ofNat 64 i).toNat &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    omega
  simp [mid,BitVec.add_assoc,masked,live]

theorem load_observed (base : Word) (pos : s.rip = base + 1167#64) :
    observed s (⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := BitVec.ofInt 64 (x86XDelta-1174)}),7⟩) = some [⟨false,xAddr base,8⟩] := by
  have atX : base + (1174#64 + BitVec.ofInt 64 (x86XDelta - 1174)) = xAddr base := rfl
  simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,
    pos,BitVec.add_assoc,atX]

theorem param_grants (pos : s.rip = start.rip + 1167#64)
    (read : ∀ j < 8, CanRead auth (xAddr start.rip + BitVec.ofNat 64 j)) :
    Grants auth paramOps s := by
  refine ⟨⟨_,load_observed _ pos,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  intro e h p hp
  simp only [List.mem_singleton] at h
  subst e
  obtain ⟨j,hj,rfl⟩ := hp
  exact read j hj

#print axioms param_checked
#print axioms load_param
#print axioms load_observed
#print axioms param_grants

end Crypto.BlsMillerLoop.X86_64
