import Proofs.Ed25519PublicKey.RISCV64ReboundCallerSeed
import Proofs.Ed25519PublicKey.RISCV64ReboundRootPhase
import Proofs.Ed25519PublicKey.LinkedScope
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (BorrowScope Region)
open Crypto.Ed25519.PublicKey (callScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside stackRegion_valid)
open Crypto.SHA512Blocks.RISCV64.Caller (callMemory)
open Crypto.Poly1305.RISCV64 (caller_enter_execution)
open Crypto.Keccak256 (CallMemory)

def reboundRVImage (s : CPU) : Region := ⟨s.pc - 3040#64, 3032⟩

def reboundRVScope (s : CPU) : BorrowScope :=
  let parent := callScope .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)
  { shared := fun p => parent.shared p ∨ (reboundRVImage s).Contains p, exclusive := parent.exclusive }

private theorem savedExpandPC (s : CPU) :
    (expandSave (publicKeyExpandEntry s)).pc = s.pc + 908#64 := by
  rw [show (expandSave (publicKeyExpandEntry s)).pc = (publicKeyExpandEntry s).pc + 28#64 from
    (caller_enter_execution (publicKeyExpandEntry s) 64).2.1, reboundExpandEntry_pc, BitVec.add_assoc]
  rfl

private theorem savedExpandDest (s : CPU) :
    (expandSave (publicKeyExpandEntry s)).reg 10#5 = (publicKeyExpandEntry s).reg 10#5 := by
  have kept := (caller_enter_execution (publicKeyExpandEntry s) 64).1
  unfold expandSave CPU.reg
  rw [kept]
  simp (config := {decide := true}) [Crypto.RISCV64.CPU.put]

structure ReboundSeedLayoutAt (s call : CPU) : Prop where
  pc : call.pc = s.pc - 3040#64
  stack : call.reg 2#5 = s.reg 2#5 - 480#64
  code : (callMemory (s.pc - 3040#64) call 56).image = reboundRVImage s
  descriptor : (callMemory (s.pc - 3040#64) call 56).input =
    regionSlice (stackRegion (s.reg 2#5) 1664) 1184 56
  output : (callMemory (s.pc - 3040#64) call 56).digest =
    regionSlice (stackRegion (s.reg 2#5) 1664) 1360 64
  frame : (callMemory (s.pc - 3040#64) call 56).frame =
    regionSlice (stackRegion (s.reg 2#5) 1664) 0 1184
  link : call.reg 1#5 = s.pc + 958#64
  savedOutput : call.reg 8#5 = call.reg 11#5

abbrev ReboundSeedLayout (s : CPU) := ReboundSeedLayoutAt s (reboundHashEntry (publicKeyExpandEntry s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem seedLayoutOfCall (s saved call : CPU) {seed : Vector UInt8 32}
    (effects : ExpandHashEntryView saved call seed)
    (savedStack : saved.reg 2#5 = s.reg 2#5 - 1664#64 + 1184#64)
    (savedOutput : saved.reg 10#5 = s.reg 2#5 - 304#64)
    (savedPc : saved.pc = s.pc + 908#64) : ReboundSeedLayoutAt s call := by
  have stack : call.reg 2#5 = s.reg 2#5 - 480#64 := by
    exact (effects.stack.trans savedStack).trans (by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
  have outputAddr : call.reg 11#5 = s.reg 2#5 - 304#64 :=
    effects.dest.trans savedOutput
  have pc : call.pc = s.pc - 3040#64 :=
    effects.target.trans ((congrArg (· - 3948#64) savedPc).trans (by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl))
  have link : call.reg 1#5 = s.pc + 958#64 :=
    effects.link.trans ((congrArg (· + 50#64) savedPc).trans (by rw [BitVec.add_assoc]; rfl))
  refine ⟨pc, stack, rfl, ?_, ?_, ?_, link, effects.savedDst.trans effects.dest.symm⟩
  · have src : call.reg 10#5 = s.reg 2#5 - 1664#64 + 1184#64 :=
      effects.descriptor.trans savedStack
    exact congrArg (fun p => Region.mk p 56) src
  · have src : call.reg 11#5 = s.reg 2#5 - 1664#64 + 1360#64 := outputAddr.trans (by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
    exact congrArg (fun p => Region.mk p 64) src
  · have src : call.reg 2#5 - 1184#64 = s.reg 2#5 - 1664#64 + BitVec.ofNat 64 0 := by
      rw [stack, BitVec.sub_sub, BitVec.add_zero]
      rfl
    exact congrArg (fun p => Region.mk p 1184) src

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reboundSeedLayout {s : CPU} {seed : Vector UInt8 32}
    (encoded : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seed) : ReboundSeedLayout s :=
  seedLayoutOfCall s (expandSave (publicKeyExpandEntry s)) (reboundHashEntry (publicKeyExpandEntry s))
    (expandHashEntry_effect _ seed encoded) (reboundExpandSeedStack s)
    ((savedExpandDest s).trans ((expandDest_stack s).trans (reboundExpandEntry_stack s))) (savedExpandPC s)

end Crypto.Ed25519.PublicKey.RISCV64
