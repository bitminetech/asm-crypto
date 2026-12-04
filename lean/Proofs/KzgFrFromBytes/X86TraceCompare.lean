import Proofs.KzgFrFromBytes.X86TracePrefix

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86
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
    (fits : site + 7 ≤ x86R2Offset - 72 + limb) (live : s.ms = none) :
    observe (compareWord (if carry then .sbb else .sub) limb site width) s =
      some (limbEvents s base carry limb site width) := by
  have load := word_load s limb width live
  cases carry <;>
    simp only [compareWord, limbEvents, Bool.false_eq_true, Bool.true_eq, if_true, if_false, observe, load] <;>
    simp [fromAddresses, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      fromReg, Ea.addr, Ea.offset, loadWord, slot, pc, rip_address base limb site fits]

def compareEvents (base sp : Val) : List Event :=
  fromAddresses compareLimbs (base + 63#64)
    [slot false sp, slot false (modulusAddress base),
     slot false (sp + 8#64), slot false (modulusAddress base + 8#64),
     slot false (sp + 16#64), slot false (modulusAddress base + 16#64),
     slot false (sp + 24#64), slot false (modulusAddress base + 24#64)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem observe_comparison (s : Cpu) (base : Val) (start : s.rip = base + 63#64) (live : s.ms = none) :
    observe compareLimbs s = some (compareEvents base (s.regs.get .rsp)) := by
  let a := execute (compareWord .sub 0 67 4) s
  let b := execute (compareWord .sbb 8 79 5) a
  let c := execute (compareWord .sbb 16 91 5) b
  have site0 : s.rip + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 67 := by rw [start, BitVec.add_assoc]; rfl
  have h0 : WordComparison s a base 0 67 false := word_compare s base 0 67 4 false site0 (by decide) live
  have site1 : a.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 79 := by rw [h0.pc, BitVec.add_assoc]; rfl
  have h1 : WordComparison a b base 8 79 a.flags.cf := word_compare a base 8 79 5 true site1 (by decide) h0.live
  have site2 : b.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 91 := by rw [h1.pc, BitVec.add_assoc]; rfl
  have h2 : WordComparison b c base 16 91 b.flags.cf := word_compare b base 16 91 5 true site2 (by decide) h1.live
  have site3 : c.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 103 := by rw [h2.pc, BitVec.add_assoc]; rfl
  have split : compareLimbs = compareWord .sub 0 67 4 ++ (compareWord .sbb 8 79 5 ++
    (compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5)) := rfl
  have e0 := observe_compare_word s base 0 67 4 false site0 (by decide) live
  have e1 := observe_compare_word a base 8 79 5 true site1 (by decide) h0.live
  have e2 := observe_compare_word b base 16 91 5 true site2 (by decide) h1.live
  have e3 := observe_compare_word c base 24 103 5 true site3 (by decide) h2.live
  change observe (compareWord .sub 0 67 4) s = _ at e0
  change observe (compareWord .sbb 8 79 5) a = _ at e1
  change observe (compareWord .sbb 16 91 5) b = _ at e2
  change observe (compareWord .sbb 24 103 5) c = _ at e3
  have tail1 : observe (compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5) b =
      some (limbEvents b base true 16 91 5 ++ limbEvents c base true 24 103 5) := by
    rw [observe_append, e2]
    change Option.map _ (observe (compareWord .sbb 24 103 5) c) = _
    rw [e3]
    rfl
  have tail2 : observe (compareWord .sbb 8 79 5 ++
      (compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5)) a =
      some (limbEvents a base true 8 79 5 ++ (limbEvents b base true 16 91 5 ++ limbEvents c base true 24 103 5)) := by
    rw [observe_append, e1]
    change Option.map _ (observe (compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5) b) = _
    rw [tail1]
    rfl
  rw [split, observe_append, e0]
  change Option.map _ (observe (compareWord .sbb 8 79 5 ++
    (compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5)) a) = _
  rw [tail2]
  simp only [limbEvents, compareEvents, compareLimbs, compareWord, List.cons_append, List.nil_append, Option.map_some, fromAddresses, loadWord, Bool.false_eq_true, Bool.true_eq, if_true, if_false, start, h0.pc,
    h1.pc, h2.pc, h0.stack, h1.stack, h2.stack, BitVec.add_zero, BitVec.add_assoc]
  rfl

def decisionEvents (base sp src : Val) : List Event :=
  inputEvents base sp src ++ compareEvents base (sp - 88#64) ++ [(base + 110#64, test, [])]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem observe_decision {base : Val} (c : Invocation base) :
    observe (beforeTest ++ [test]) c.cpu = some (decisionEvents base (c.cpu.regs.get .rsp) (c.cpu.regs.get .rsi)) := by
  have pc : (loaded c.cpu).rip = base + 63#64 :=
    (loaded_pc c.cpu).trans (congrArg (· + 63#64) c.pc)
  have split : execute beforeTest c.cpu = comparedState c.cpu := by
    rw [beforeTest, execute_append, input_effect _ c.live]; rfl
  have branch : observe [test] (comparedState c.cpu) = some [(base + 110#64, test, [])] := by
    simp only [observe, (comparison c).pc]
    rfl
  rw [observe_append, split, branch, beforeTest, observe_append, input_effect _ c.live, observe_input _ c.live,
    observe_comparison _ _ pc (loaded_live _ c.live), loaded_stack, c.pc]
  rfl

end Crypto.Kzg.FrFromBytes.X86_64
