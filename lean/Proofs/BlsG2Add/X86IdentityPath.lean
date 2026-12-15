import Proofs.BlsG2Add.X86Predicates

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6100000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double (pointRegion zeroPair)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem scan_path {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {r d : GPR}
    (before : AtWrapper c s off)
    (checked : checkSelector off (scanCode r d) = true) (side : Bool)
    (pointer : s.regs.get r = source (layout c.cpu) side)
    (held : ∀ r ∈ ([.rbx,.rbp,.r12,.rsp] : List GPR), r ≠ d) :
    let out := execute (scanCode r d) s
    LinkedReplay (family base) c.authority s (selectorEvents (scanCode r d) s) out ∧
      AtWrapper c out (off+107) ∧ out.mem = s.mem ∧
      out.regs.get d = mask (zeroPair (inputValue (layout c.cpu) (byteView s.mem) side 2)) := by
  let out := execute (scanCode r d) s
  obtain ⟨value,mem,pc,live⟩ := scan_value s r d before.ready.live
  have reads (i : Fin 12) : CanReadQ c.authority (s.regs.get r+192#64+BitVec.ofNat 64 (8 * i.val)) := by
    intro p hit
    obtain ⟨j,bound,rfl⟩ := hit
    change j < 8 at bound
    rw [pointer,BitVec.add_assoc,BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,
      ← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact c.readSource side _ (caller_region_contains_offset _ (c.sourceValid side) _ (by change _ < 288; have := i.isLt; omega))
  have run := selector_replay checked before.ready.pc (by simpa only [Image.addr,c.pc] using before.ready.placed.images .wrapper)
    (by simpa only [Image.addr,c.pc] using c.codeRights .wrapper) (scan_data _ _ _ _ before.ready.live reads) live
  have atNext : out.rip = base+BitVec.ofNat 64 (off+107) := by
    rw [show out.rip = _ from pc,before.ready.pc,BitVec.ofNat_add,BitVec.add_assoc]
  have keeps (q : GPR) (present : q ∈ ([.rbx,.rbp,.r12,.rsp] : List GPR)) : out.regs.get q = s.regs.get q := by
    have diff := held q present
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl <;>
      exact scan_keeps s r d _ before.ready.live diff (by decide) (by decide)
  refine ⟨run,wrapper_keeps c before run atNext live mem keeps,mem,?_⟩
  rw [show out.regs.get d = _ from value,pointer]
  rfl

structure IdentityBoth {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  ready : AtWrapper c out 1474
  memory : out.mem = s.mem
  firstMask : out.regs.get .r10 = mask (zeroPair (inputValue (layout c.cpu) (byteView s.mem) false 2))
  secondMask : out.regs.get .r11 = mask (zeroPair (inputValue (layout c.cpu) (byteView s.mem) true 2))
  xMask : out.regs.get .r14 = s.regs.get .r14
  yMask : out.regs.get .r15 = s.regs.get .r15

def testedBoth (s : Cpu) := secondScanned (firstScanned s)

def identityEvents (s : Cpu) := selectorEvents (scanCode .rbx .r10) s ++ selectorEvents (scanCode .rbp .r11) (firstScanned s)

attribute [local irreducible] execute

theorem identity_both {base : Val} (c : Invocation base) {s : Cpu} (before : AtWrapper c s 1260) :
    LinkedReplay (family base) c.authority s (identityEvents s) (testedBoth s) ∧ IdentityBoth c s (testedBoth s) := by
  obtain ⟨first,firstReady,firstMem,firstMask⟩ := scan_path c before exact_replay_selectors.2.2.1 false
    before.ready.pointers.first (by decide +kernel)
  obtain ⟨second,secondReady,secondMem,secondMask⟩ := scan_path c firstReady exact_replay_selectors.2.2.2.1 true
    firstReady.ready.pointers.second (by decide +kernel)
  have secondValue : (testedBoth s).regs.get .r11 =
      mask (zeroPair (inputValue (layout c.cpu) (byteView s.mem) true 2)) := by
    rw [show (testedBoth s).regs.get .r11 = _ from secondMask,firstMem]
  refine ⟨first.append second,⟨secondReady,secondMem.trans firstMem,?_,secondValue,?_,?_⟩⟩
  · exact (scan_keeps _ _ _ _ firstReady.ready.live (by decide) (by decide) (by decide)).trans firstMask
  · exact (scan_keeps _ _ _ _ firstReady.ready.live (by decide) (by decide) (by decide)).trans
      (scan_keeps _ _ _ _ before.ready.live (by decide) (by decide) (by decide))
  · exact (scan_keeps _ _ _ _ firstReady.ready.live (by decide) (by decide) (by decide)).trans
      (scan_keeps _ _ _ _ before.ready.live (by decide) (by decide) (by decide))

end Crypto.BlsG2Add.X86_64
