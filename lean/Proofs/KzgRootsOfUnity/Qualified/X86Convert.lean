import Proofs.KzgRootsOfUnity.Qualified.X86GenerateInvoke
import Proofs.KzgFrFromU64.X86Equal

import Proofs.KzgFrFromU64.X86Equal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read64 savedReg)
open Crypto.Kzg.FrFromU64.X86_64 (inputValue finished answer stack)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)

private theorem generator_value : Crypto.Kzg.FrFromU64.referenceValue 7#64 = FrInverse.encodeValue generator := by
  decide +kernel

structure Converted (base : Val) (authority : Authority) (entry before out : Cpu) : Prop where
  trace : ∃ events : List Event, events.length ≤ Crypto.Kzg.FrFromU64.X86_64.stepBound ∧ LinkedReplay base authority before events out
  nativeTrace : ∃ (child : Crypto.Kzg.FrFromU64.X86_64.Invocation (fromU64Base base)), ∃ (a b d : List Event),
    child.cpu = before ∧ Crypto.Kzg.FrFromU64.X86_64.Path child a b d ∧
    LinkedReplay base authority before (a ++ Crypto.Kzg.FrFromU64.X86_64.edgeEvents before ++ b ++ d) out
  pc : out.rip = base + 0x65#64
  sp : out.regs.get .rsp = locals entry
  output : out.regs.get .rbx = before.regs.get .rbx
  orderReg : out.regs.get .rbp = before.regs.get .rbp
  live : out.ms = none
  frame : ∀ p, ¬(Crypto.HMACSHA256.regionSlice (stackArea entry) 64 136).Contains p →
    ¬(element (entry.regs.get .rsi) 0).Contains p → out.mem.read p = before.mem.read p
  encoded : (readLimbs out.mem (entry.regs.get .rsi)).value = FrInverse.encodeValue generator

private theorem widen_child {base : Val} (c : Crypto.Kzg.FrFromU64.X86_64.Invocation (fromU64Base base))
    {s t : Cpu} {events : List Event} (path : LinkedReplay base c.serialAuthority s events t) :
    LinkedReplay base c.authority s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form granted rest ih =>
    refine .step live fetched form ⟨?_, ?_⟩ ih
    · intro p h
      exact ⟨(granted.1 p h).1, (granted.1 p h).2.1⟩
    · intro a hit p member
      have ok := granted.2 a hit p member
      refine ⟨ok.1, ?_⟩
      cases h : a.write
      · exact (show c.serialAuthority.readable p by simpa only [h, Bool.false_eq_true, if_false] using ok.2).1
      · exact (show c.serialAuthority.writable p by simpa only [h, if_true] using ok.2).1

private theorem child_result {base : Val} (c : Crypto.Kzg.FrFromU64.X86_64.Invocation base) :
    readLimbs (finished c.cpu).mem (Crypto.Kzg.FrFromU64.X86_64.outputRegion c.cpu).base = answer c.cpu := by
  have word (i : Fin 4) : (finished c.cpu).mem.readSize .q ((Crypto.Kzg.FrFromU64.X86_64.outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrMul.X86_64.outputWord (answer c.cpu) i.val := by
    rw [c.return_facts.memory, byteView_read64, c.mul_result.memory, c.ready.destination]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have low := word 0
  have midLow := word 1
  have midHigh := word 2
  have high := word 3
  simp only [Crypto.Kzg.FrMul.X86_64.outputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero,
    BitVec.add_zero] at low midLow midHigh high
  change (finished c.cpu).mem.readSize .q ((Crypto.Kzg.FrFromU64.X86_64.outputRegion c.cpu).base + 16#64) = (answer c.cpu).midHigh at midHigh
  change (finished c.cpu).mem.readSize .q ((Crypto.Kzg.FrFromU64.X86_64.outputRegion c.cpu).base + 24#64) = (answer c.cpu).high at high
  change (finished c.cpu).mem.readSize .q ((Crypto.Kzg.FrFromU64.X86_64.outputRegion c.cpu).base + 8#64) = (answer c.cpu).midLow at midLow
  simp only [readLimbs, ← byteView_read64, low, midLow, midHigh, high]

theorem run_generator {base : Val} {entry before : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) (ready : Prepared c before) :
    ∃ out, Converted base c.authority entry before out := by
  obtain ⟨_, _, prepared⟩ := ready.path
  obtain ⟨child, rfl, authority⟩ := generator_invocation c prepared ready.arguments
  obtain ⟨head, body, tail, run⟩ := child.path
  have whole := widen_child child (of_generator run.linked)
  rw [authority] at whole
  have known : generatorLiteral base ∈ fixedRegions base entry := by simp [fixedRegions]
  have input : inputValue child.cpu = 7#64 := by
    change child.cpu.mem.readSize .q (child.cpu.regs.get .rdi) = _
    rw [ready.arguments.input]
    have stable := c.fixed_word prepared known 0 (by change 8 ≤ 8; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using stable.trans
      (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using c.generatorValue)
  have words := child_result child
  have wordsValue : (answer child.cpu).value = FrInverse.encodeValue generator := by
    have bytes := child.mul_value
    rw [input] at bytes
    have native := congrArg ofLE bytes
    change ofLE (EthLib.Base.ByteOrder.toLE 32 (answer child.cpu).value) =
      ofLE (EthLib.Base.ByteOrder.toLE 32 (Crypto.Kzg.FrFromU64.referenceValue 7#64)) at native
    have bound : FrInverse.encodeValue generator < 256 ^ 32 :=
      (FrInverse.encoded_canonical generator).trans (by decide +kernel)
    have fit : (answer child.cpu).value < 256 ^ 32 := (answer child.cpu).value_lt
    have low := (ofLE_toLE 32 (answer child.cpu).value).trans (Nat.mod_eq_of_lt fit)
    have high : ofLE (EthLib.Base.ByteOrder.toLE 32 (Crypto.Kzg.FrFromU64.referenceValue 7#64)) =
        FrInverse.encodeValue generator := by
      rw [ofLE_toLE, generator_value]
      exact Nat.mod_eq_of_lt bound
    exact low.symm.trans (native.trans high)
  have returned := child.return_facts
  have pc : (finished child.cpu).rip = base + 0x65#64 := returned.pc.trans ready.arguments.link
  have sp : (finished child.cpu).regs.get .rsp = locals entry := by
    rw [returned.stack]
    change child.cpu.regs.get .rsp + 8#64 = _
    rw [ready.arguments.stack, childStack, BitVec.sub_add_cancel]
  have dest : (Crypto.Kzg.FrFromU64.X86_64.outputRegion child.cpu).base = entry.regs.get .rsi := ready.arguments.output
  rw [dest] at words
  have count : (head ++ Crypto.Kzg.FrFromU64.X86_64.edgeEvents child.cpu ++ body ++ tail).length =
      Crypto.Kzg.FrFromU64.X86_64.stepBound := by
    simp [Crypto.Kzg.FrFromU64.X86_64.edgeEvents, Crypto.Kzg.FrFromU64.X86_64.stepBound,
      run.entry.event_count, run.child.event_count, run.tail.event_count,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨_, ⟨⟨_, count.le, whole⟩, ⟨child, head, body, tail, rfl, run, whole⟩, pc, sp, returned.saved 0, returned.saved 1, returned.live, ?_,
    (congrArg Words.value words).trans wordsValue⟩⟩
  intro p stackOutside destOutside
  have stackPlace := generator_owned_slice ready.arguments.stack
  have destPlace : Crypto.Kzg.FrFromU64.X86_64.outputRegion child.cpu = element (entry.regs.get .rsi) 0 := by
    change (⟨child.cpu.regs.get .rsi, 32⟩ : Region) = _
    rw [ready.arguments.output]
    simp [element, outputRegion, Crypto.HMACSHA256.regionSlice]
  apply run.linked.keeps_unwritable
  intro w
  rcases w.2 with frame | output
  · exact stackOutside (stackPlace ▸ frame)
  · exact destOutside (destPlace ▸ output)

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
