import Proofs.BlsFp2MulFp.X86LeafMul

namespace Crypto.BlsFp2MulFp.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFp2MulFp.ARM64 (Destination Left Right)
open Crypto.BlsFp2Mul (fieldValue read_field_agree FieldWrite)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)

def resultState (site : Site) (start curr : Cpu) : Cpu :=
  execute leafCode (actualEntry site start curr)

def siteHead (site : Site) (curr : Cpu) : List Event :=
  observations (arguments site) curr ++ [callEvent site (actualArgs site curr)]

def SiteObservation (site : Site) (start curr : Cpu) (events : List Event) : Prop :=
  ∃ tail, LeafObservation start (actualEntry site start curr) tail ∧
    events = siteHead site curr ++ tail

structure Stage {base : Val} (c : Invocation base) (site : Site) (s t : Cpu) where
  scalar : ScalarStep (layout c.cpu) site.index (byteView s.mem) (byteView t.mem)
  pointers : Pointers c.cpu t
  pc : t.rip = x86Resume site c.cpu.rip
  live : t.ms = none

private theorem backup {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (q : Val)
    (outside : ¬(layout c.cpu).spill.Contains q) :
    (backingMemory (actualEntry site c.cpu curr)).cells q = (byteView curr.mem).cells q := by
  exact (pushed_memory_frame c site ready ptrs q outside).trans (call_memory_frame c site ready ptrs q outside)

attribute [local irreducible] execute actualArgs actualEntry byteView memoryWords

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem one_stage {base : Val} (c : Invocation base) {curr : Cpu} {past : List Event}
    (path : Path c.cpu c.authority c.cpu past curr) (site : Site) (ptrs : Pointers c.cpu curr)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset site)) (live : curr.ms = none)
    (bounded : fieldValue (byteView curr.mem) (layout c.cpu).scalar < modulus) :
    ∃ events, Path c.cpu c.authority curr events (resultState site c.cpu curr) ∧
      Nonempty (Stage c site curr (resultState site c.cpu curr)) ∧ SiteObservation site c.cpu curr events := by
  let entry := actualEntry site c.cpu curr
  let out := resultState site c.cpu curr
  obtain ⟨head, ready⟩ := enter_prepared c site (path.keeps_placed c.placed) ptrs pc live
  have through := path.append head
  have aPtr := ready.left.trans (ptrs.left site)
  have bPtr := ready.right.trans (ptrs.scalar)
  have outPtr := ready.destination.trans (ptrs.destination site)
  have inputs := operand_fields c site
  have separate := child_apart_operands c site
  have aWords : memoryWords entry (srcA entry) =
      readWords (byteView curr.mem) ((Left site).base (layout c.cpu)) := by
    simp only [Crypto.BlsFp2MulNr.X86_64.words_view, srcA]
    rw [aPtr]
    apply read_field_agree _ inputs.1
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.1 p ⟨write, h⟩)
  have bWords : memoryWords entry (srcB entry) =
      readWords (byteView curr.mem) ((Right site).base (layout c.cpu)) := by
    simp only [Crypto.BlsFp2MulNr.X86_64.words_view, srcB]
    rw [bPtr]
    apply read_field_agree _ inputs.2
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.2 p ⟨write, h⟩)
  obtain ⟨_, tail, ⟨scalar⟩, regs, seen⟩ := run_multiply c site ptrs ready (through.keeps_placed c.placed)
    (PoolReady.of_path c through) (by rw [bWords]; exact bounded)
  have scalarValue : scalar.words.value = Crypto.BlsFpMul.referenceValue
      (fieldValue (byteView curr.mem) ((Left site).base (layout c.cpu)))
      (fieldValue (byteView curr.mem) ((Right site).base (layout c.cpu))) := by
    have raw := scalar.value
    change scalar.words.value = Crypto.BlsFpMul.referenceValue (memoryWords entry (srcA entry)).value
      (memoryWords entry (srcB entry)).value at raw
    rw [aWords, bWords] at raw
    exact raw
  have effect : FieldWrite (backingMemory entry) (byteView out.mem)
      ((Destination site).base (layout c.cpu)) scalar.words := by
    have stored : FieldWrite (backingMemory entry) (byteView out.mem) (entry.regs.get .rdi) scalar.words := scalar.effect
    rwa [outPtr] at stored
  have stackRestored : out.regs.get .rsp = (c.cpu.regs.get .rsp - 56#64) := by
    rw [show out.regs.get .rsp = entry.regs.get .rsp + 8#64 from scalar.stack, ready.stack, BitVec.sub_add_cancel]
    exact ptrs.stack
  exact ⟨_, head.append tail, ⟨⟨⟨_, _, effect, backup c site ready ptrs, scalarValue⟩,
    ⟨regs.out.trans (ready.outSaved.trans ptrs.output), regs.left.trans (ready.inSaved.trans ptrs.input),
      regs.right.trans (ready.scalarSaved.trans ptrs.scalar), stackRestored⟩,
    scalar.returns.trans ready.link, scalar.live⟩⟩, ⟨_, seen, rfl⟩⟩

end Crypto.BlsFp2MulFp.X86_64
