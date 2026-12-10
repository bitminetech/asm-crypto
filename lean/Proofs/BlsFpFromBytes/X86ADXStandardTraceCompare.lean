import Proofs.BlsFpFromBytes.X86ADXStandardTracePrefix

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append fromAddresses slot locals)

def limbEvents (s : Cpu) (base : Val) (carry : Bool) (limb site width : Nat) : List Event :=
  fromAddresses (compareWord (if carry then .sbb else .sub) limb site width) s.rip
    [slot false (s.regs.get .rsp + BitVec.ofNat 64 limb),
      slot false (modulusAddress base + BitVec.ofNat 64 limb)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem observe_compare_word (s : Cpu) (base : Val) (limb site width : Nat) (carry : Bool)
    (pc : s.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 site)
    (fits : site + 7 ≤ x86PoolDelta + limb) (live : s.ms = none) :
    observe (compareWord (if carry then .sbb else .sub) limb site width) s =
      some (limbEvents s base carry limb site width) := by
  have load := word_load s limb width live
  cases carry <;>
    simp only [compareWord, limbEvents, Bool.false_eq_true, Bool.true_eq, if_true, if_false, observe, load] <;>
    simp [fromAddresses, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      fromReg, Ea.addr, Ea.offset, loadWord, slot, pc, rip_address base limb site fits]

def compareEvents (base sp : Val) : List Event :=
  fromAddresses compareLimbs (base + 87#64)
    [slot false sp, slot false (modulusAddress base),
     slot false (sp + 8#64), slot false (modulusAddress base + 8#64),
     slot false (sp + 16#64), slot false (modulusAddress base + 16#64),
     slot false (sp + 24#64), slot false (modulusAddress base + 24#64),
     slot false (sp + 32#64), slot false (modulusAddress base + 32#64),
     slot false (sp + 40#64), slot false (modulusAddress base + 40#64)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem observe_comparison (s : Cpu) (base : Val) (start : s.rip = base + 87#64) (live : s.ms = none) :
    observe compareLimbs s = some (compareEvents base (s.regs.get .rsp)) := by
  let a := execute (compareWord .sub 0 91 4) s
  let b := execute (compareWord .sbb 8 103 5) a
  let c := execute (compareWord .sbb 16 115 5) b
  let d := execute (compareWord .sbb 24 127 5) c
  let e := execute (compareWord .sbb 32 139 5) d
  have site0 : s.rip + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 91 := by rw [start, BitVec.add_assoc]; rfl
  have h0 : WordComparison s a base 0 91 false := word_compare s base 0 91 4 false site0 (by decide) live
  have e0 := observe_compare_word s base 0 91 4 false site0 (by decide) live
  change observe (compareWord .sub 0 91 4) s = _ at e0
  have site1 : a.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 103 := by rw [h0.pc, BitVec.add_assoc]; rfl
  have h1 : WordComparison a b base 8 103 a.flags.cf := word_compare a base 8 103 5 true site1 (by decide) h0.live
  have e1 := observe_compare_word a base 8 103 5 true site1 (by decide) h0.live
  change observe (compareWord .sbb 8 103 5) a = _ at e1
  have site2 : b.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 115 := by rw [h1.pc, BitVec.add_assoc]; rfl
  have h2 : WordComparison b c base 16 115 b.flags.cf := word_compare b base 16 115 5 true site2 (by decide) h1.live
  have e2 := observe_compare_word b base 16 115 5 true site2 (by decide) h1.live
  change observe (compareWord .sbb 16 115 5) b = _ at e2
  have site3 : c.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 127 := by rw [h2.pc, BitVec.add_assoc]; rfl
  have h3 : WordComparison c d base 24 127 c.flags.cf := word_compare c base 24 127 5 true site3 (by decide) h2.live
  have e3 := observe_compare_word c base 24 127 5 true site3 (by decide) h2.live
  change observe (compareWord .sbb 24 127 5) c = _ at e3
  have site4 : d.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 139 := by rw [h3.pc, BitVec.add_assoc]; rfl
  have h4 : WordComparison d e base 32 139 d.flags.cf := word_compare d base 32 139 5 true site4 (by decide) h3.live
  have e4 := observe_compare_word d base 32 139 5 true site4 (by decide) h3.live
  change observe (compareWord .sbb 32 139 5) d = _ at e4
  have site5 : e.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 151 := by rw [h4.pc, BitVec.add_assoc]; rfl
  have e5 := observe_compare_word e base 40 151 5 true site5 (by decide) h4.live
  change observe (compareWord .sbb 40 151 5) e = _ at e5
  have split : compareLimbs = compareWord .sub 0 91 4 ++ (compareWord .sbb 8 103 5 ++ (compareWord .sbb 16 115 5 ++ (compareWord .sbb 24 127 5 ++ (compareWord .sbb 32 139 5 ++ (compareWord .sbb 40 151 5))))) := rfl
  rw [split]
  rw [observe_append, e0]
  rw [observe_append, e1]
  rw [observe_append, e2]
  rw [observe_append, e3]
  rw [observe_append, e4]
  rw [e5]
  simp only [limbEvents, compareEvents, compareLimbs, compareWord, List.cons_append, List.nil_append, Option.map_some, fromAddresses, loadWord, Bool.false_eq_true, Bool.true_eq, if_true, if_false, start, h0.pc, h0.stack, h1.pc, h1.stack, h2.pc, h2.stack, h3.pc, h3.stack, h4.pc, h4.stack, BitVec.add_zero, BitVec.add_assoc]
  rfl

def decisionEvents (base sp src : Val) : List Event :=
  inputEvents base sp src ++ compareEvents base (sp - 104#64) ++ [(base + 158#64, test, [])]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem observe_decision {base : Val} (c : Invocation base) :
    observe (beforeTest ++ [test]) c.cpu = some (decisionEvents base (c.cpu.regs.get .rsp) (c.cpu.regs.get .rdi)) := by
  have pc : (loaded c.cpu).rip = base + 87#64 :=
    (loaded_pc c.cpu).trans (congrArg (· + 87#64) c.pc)
  have split : execute beforeTest c.cpu = comparedState c.cpu := by
    rw [beforeTest, execute_append, input_effect _ c.live]; rfl
  have branch : observe [test] (comparedState c.cpu) = some [(base + 158#64, test, [])] := by
    simp only [observe, (comparison c).pc]
    rfl
  rw [observe_append, split, branch, beforeTest, observe_append, input_effect _ c.live, observe_input _ c.live,
    observe_comparison _ _ pc (loaded_live _ c.live), loaded_stack, c.pc]
  rfl

end Crypto.BlsFpFromBytes.StandardADXX86_64
