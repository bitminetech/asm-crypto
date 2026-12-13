import Proofs.BlsFp2MulStandard.X86LeafAddSub
import Proofs.BlsFp2MulStandard.X86LeafMul


namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFp2Mul (fieldValue read_field_agree FieldWrite)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)

def resultState (sha : Bool) (site : Site) (start curr : Cpu) : Cpu :=
  execute (leafCode sha site.op) (actualEntry sha site start curr)

def siteHead (sha : Bool) (site : Site) (curr : Cpu) : List Event :=
  observations (arguments site) curr ++ [callEvent sha site (prepared site curr)]

def SiteObservation (sha : Bool) (site : Site) (start curr : Cpu) (authority : Authority) (events : List Event) : Prop :=
  ∃ tail, LeafObservation sha site.op start authority (actualEntry sha site start curr) tail ∧
    events = siteHead sha site curr ++ tail

structure Stage {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (s t : Cpu) where
  status : t.regs.get .rax = 0#64
  scalar : ScalarStep site (layout c.cpu) (childSpill c.cpu) (byteView s.mem) (byteView t.mem)
  pointers : Pointers c.cpu t
  pc : t.rip = resume site c.cpu.rip
  live : t.ms = none

private theorem backup {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr) (q : Val)
    (outside : ¬(childSpill c.cpu).Contains q) :
    (backingMemory sha site.op (actualEntry sha site c.cpu curr)).cells q = (byteView curr.mem).cells q := by
  cases op : site.op
  case multiply => exact (saved_frame c site ready ptrs q outside).trans (call_memory_frame c site ready ptrs q outside)
  case add => exact call_memory_frame c site ready ptrs q outside
  case subtract => exact call_memory_frame c site ready ptrs q outside

private theorem run_leaf {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady sha site c.cpu curr)
    (placed : Placed sha c.cpu (actualEntry sha site c.cpu curr) c.authority) (pool : PoolReady sha c.cpu (actualEntry sha site c.cpu curr))
    (left : (memoryWords (actualEntry sha site c.cpu curr) (srcA (actualEntry sha site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry sha site c.cpu curr) (srcB (actualEntry sha site c.cpu curr))).value < modulus) :
    let entry := actualEntry sha site c.cpu curr
    let out := resultState sha site c.cpu curr
    ∃ events, Path sha c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult sha site.op entry out) ∧ CapturedRegisters entry out ∧
      LeafObservation sha site.op c.cpu c.authority entry events := by
  unfold resultState
  cases op : site.op
  case multiply =>
    cases sha
    · exact run_baseline c site op ptrs ready placed pool right
    · exact run_adx c site op ptrs ready placed pool right
  case add => exact run_add c site op ptrs ready placed pool left right
  case subtract => exact run_subtract c site op ptrs ready placed pool left right

attribute [local irreducible] execute prepared actualEntry byteView memoryWords

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem one_stage {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} {past : List Event}
    (path : Path sha c.cpu c.authority c.cpu past curr) (site : Site) (ptrs : Pointers c.cpu curr)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset site)) (live : curr.ms = none)
    (bounds : (memoryValues (layout c.cpu) (byteView curr.mem) site.arguments.left) < modulus ∧
      (memoryValues (layout c.cpu) (byteView curr.mem) site.arguments.right) < modulus) :
    ∃ events, Path sha c.cpu c.authority curr events (resultState sha site c.cpu curr) ∧
      Nonempty (Stage c site curr (resultState sha site c.cpu curr)) ∧ SiteObservation sha site c.cpu curr c.authority events := by
  let entry := actualEntry sha site c.cpu curr
  let out := resultState sha site c.cpu curr
  obtain ⟨head, ready⟩ := enter_prepared c site (path.keeps_placed c.placed) ptrs pc live
  have through := path.append head
  have aPtr := ready.left.trans (ptrs.resolve site.arguments.left)
  have bPtr := ready.right.trans (ptrs.resolve site.arguments.right)
  have outPtr := ready.destination.trans (ptrs.resolve site.arguments.result)
  have inputs := operand_fields c site
  have separate := child_apart_operands c site
  have aWords : memoryWords entry (srcA entry) =
      readWords (byteView curr.mem) (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.left) := by
    simp only [words_view, srcA]
    rw [aPtr]
    apply read_field_agree _ inputs.1
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.1 p ⟨write, h⟩)
  have bWords : memoryWords entry (srcB entry) =
      readWords (byteView curr.mem) (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.right) := by
    simp only [words_view, srcB]
    rw [bPtr]
    apply read_field_agree _ inputs.2
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.2 p ⟨write, h⟩)
  obtain ⟨_, tail, ⟨scalar⟩, regs, seen⟩ := run_leaf c site ptrs ready (Path.keeps_placed through c.placed)
    (PoolReady.of_path c through) (by rw [aWords]; exact bounds.1) (by rw [bWords]; exact bounds.2)
  have scalarValue : scalar.words.value = site.op.compute
      (fieldValue (byteView curr.mem) (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.left))
      (fieldValue (byteView curr.mem) (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.right)) := by
    have raw := scalar.value
    change scalar.words.value = site.op.compute (memoryWords entry (srcA entry)).value
      (memoryWords entry (srcB entry)).value at raw
    rw [aWords, bWords] at raw
    exact raw
  have effect : FieldWrite (backingMemory sha site.op entry) (byteView out.mem)
      (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.result) scalar.words := by
    have stored : FieldWrite (backingMemory sha site.op entry) (byteView out.mem) (entry.regs.get .rdx) scalar.words := scalar.effect
    rwa [outPtr] at stored
  have stackRestored : out.regs.get .rsp = (layout c.cpu).work := by
    rw [show out.regs.get .rsp = entry.regs.get .rsp + 8#64 from scalar.stack, ready.stack, BitVec.sub_add_cancel]
    exact ptrs.scratch
  exact ⟨_, head.append tail, ⟨⟨scalar.status, ⟨_, _, effect, backup c site ready ptrs, scalarValue⟩,
    ⟨regs.out.trans (ready.outSaved.trans ptrs.result), regs.left.trans (ready.inSaved.trans ptrs.left),
      regs.right.trans (ready.rightSaved.trans ptrs.right), stackRestored⟩,
    scalar.returns.trans ready.link, scalar.live⟩⟩, ⟨_, seen, rfl⟩⟩

end Crypto.BlsFp2MulStandard.X86_64
