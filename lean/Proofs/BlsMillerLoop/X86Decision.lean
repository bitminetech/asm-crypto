import Proofs.BlsMillerLoop.X86Parameter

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

open Crypto.BlsFp12CyclotomicPow.X86_64 (shiftExponent lowBit shiftKeeps dataTestKeeps)
open Crypto.X25519.Invert.X86_64 (shift_data test_data)

def decision (s : Cpu) :=
  X86.step skipMultiply (X86.step lowBit (X86.step shiftExponent (loadParam s)))
def optionPC (i : Nat) : Nat := if bit i then passStart true else 1275

def decisionEvents (base : Word) : List Event :=
  [(base+1167#64,⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := BitVec.ofInt 64 (x86XDelta-1174)}),7⟩,
      [⟨false,xAddr base,8⟩]),
   (base+1174#64,⟨.mov .d (.reg .rcx) (.reg .r14),3⟩,[]),
   (base+1177#64,shiftExponent,[]),(base+1180#64,lowBit,[]),(base+1182#64,skipMultiply,[])]

theorem decision_checked : decodeAt 1177 = some shiftExponent ∧
    decodeAt 1180 = some lowBit ∧ decodeAt 1182 = some skipMultiply := by decide +kernel

structure Decision (base : Word) (i : Nat) (s t : Cpu) : Prop where
  regs : Fixed s t
  idx : Index i t
  pc : t.rip = base + BitVec.ofNat 64 (optionPC i)
  stack : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  live : t.ms = none

theorem load_trace (base : Word) (pos : s.rip = base + 1167#64) (live : s.ms = none) :
    loadTrace s = (decisionEvents base).take 2 := by
  simp only [loadTrace,paramOps,observations,load_observed base pos,Option.getD_some]
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp [decisionEvents,pos,BitVec.add_assoc]
  rfl

variable [FeatureProfile]
local instance : BlsFp12CyclotomicPow.X86_64.FeatureProfile := ⟨BlsG2Double.X86_64.hasADX⟩

theorem decision_effect {base : Word} (pos : s.rip = base + 1167#64) (live : s.ms = none)
    (idx : Index i s) (hi : i ≤ 62) (value : s.mem.readSize .q (xAddr base) = parameter)
    (safe : canonical (base + 1275#64) = true) : Decision base i s (decision s) := by
  let u := loadParam s
  let sh := X86.step shiftExponent u
  let test := X86.step lowBit sh
  have load := load_param base pos live idx hi value
  have ok : u.ms = none := by unfold u;rw [load];exact live
  have pc : u.rip = base + 1177#64 := by unfold u;rw [load]
  have counter : u.regs.get .rcx = BitVec.ofNat 64 i := by unfold u;rw [load];simp
  have x : u.regs.get .rax = parameter := by
    unfold u;rw [load];simp (config := {decide := true}) [Regs.get_set_ne]
  have target : canonical (u.rip + 98#64) = true := by rw [pc,BitVec.add_assoc];exact safe
  obtain ⟨done,live',mem⟩ := select_add u hi ok counter x target
  obtain ⟨_,pc1,l1,_⟩ := shift_data u ok
  obtain ⟨_,pc2,l2,_⟩ := test_data sh l1
  have jump : canonical (test.rip + BitVec.ofNat 64 2 + 91#64) = true := by
    rw [show test.rip = sh.rip + 2#64 from pc2,show sh.rip = u.rip + 3#64 from pc1,
      BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    exact target
  have regs : (decision s).regs = test.regs := by
    change (X86.step ⟨.jcc .e 91#64,2⟩ test).regs = _
    rw [step_jcc (s := test) .e 91#64 l2 (fun _ => jump)]
  have kept (r : GPR) (notA : r ≠ .rax) (notC : r ≠ .rcx) :
      (decision s).regs.get r = s.regs.get r := by
    rw [regs,show test.regs = sh.regs from dataTestKeeps sh l1,
      show sh.regs.get r = u.regs.get r from shiftKeeps u ok _ notA]
    unfold u
    rw [load];simp [Regs.get_set_ne,Ne.symm notA,Ne.symm notC]
  refine ⟨?_,⟨(kept .r14 (by decide) (by decide)).trans idx.idx⟩,?_,
    kept _ (by decide) (by decide),mem.trans ?_,live'⟩
  · constructor <;> exact kept _ (by decide) (by decide)
  · change (decision s).rip = _ at done
    rw [done,pc]
    cases h : bit i <;> simp [optionPC,h,passStart,BitVec.add_assoc]
  · unfold u;rw [load]

#print axioms decision_checked
#print axioms load_trace
#print axioms decision_effect

end Crypto.BlsMillerLoop.X86_64
