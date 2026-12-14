import Proofs.BlsFp12CyclotomicPow.X86Segment
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

inductive Child where
  | square | multiply

def Child.offset : Child → Nat
  | .square => x86SquareOffset
  | .multiply => x86MultiplyOffset

def Child.delta : Child → Int
  | .square => x86SquareDelta
  | .multiply => x86MultiplyDelta

def Child.disp (kind : Child) : Val := BitVec.ofInt 64 (kind.delta - kind.offset - 5)
def Child.site (kind : Child) : Instr := ⟨.call (.rel kind.disp), 5⟩

def Child.image : Child → Image
  | .square => .square .wrapper
  | .multiply => .multiply .wrapper

theorem decode_child (kind : Child) : decodeAt kind.offset = some kind.site := by
  cases kind
  · exact linked_sites.2.2.2.2.1
  · exact linked_sites.2.2.2.2.2.2.2.2.1

theorem child_target (start curr : Cpu) (kind : Child)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 kind.offset) :
    curr.rip + 5#64 + kind.disp = kind.image.address start := by
  rw [pc]
  cases kind <;> change start.rip + _ + 5#64 + _ = start.rip + _ <;>
    simp only [BitVec.add_assoc] <;> rfl

private theorem call_is_in_stack (start : Cpu) (valid : (stack start).Valid) (p : Val) :
    (callLink start).Contains p → (stack start).Contains p := by
  exact slice_inside _ 2920 8 valid (by change 2920 + 8 ≤ 3560; decide) (by decide) p

theorem child_call_link (start curr : Cpu) (kind : Child)
    (sp : curr.regs.get .rsp = start.regs.get .rsp - 632#64)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 kind.offset)
    (live : curr.ms = none) (canon : canonical (kind.image.address start) = true) :
    let child := step kind.site curr
    child.rip = kind.image.address start ∧
      child.regs = curr.regs.set .rsp (callLink start).base ∧
      child.mem = curr.mem.writeSize .q (callLink start).base (curr.rip + 5#64) ∧
      child.mem.readSize .q (callLink start).base = curr.rip + 5#64 ∧ child.ms = none := by
  have pushed : curr.regs.get .rsp - 8#64 = (callLink start).base := by
    rw [sp, call_link_addr]
    bv_omega
  have jump := child_target start curr kind pc
  change let child := step ⟨.call (.rel kind.disp), 5⟩ curr; _
  erw [step_call_rel (s := curr) _ live (by rwa [jump])]
  simp [pushed, jump, live, read64_write64]

theorem call_replay {base : Val} (c : Invocation base) (curr : Cpu) (kind : Child)
    (placed : Placed c.cpu curr c.authority) (live : curr.ms = none)
    (sp : curr.regs.get .rsp = c.cpu.regs.get .rsp - 632#64)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 kind.offset) :
    let events : List Event := [(curr.rip, kind.site, [⟨true, (callLink c.cpu).base, 8⟩])]
    LinkedReplay (wrapperFamily c.cpu.rip) c.authority curr events (step kind.site curr) := by
  have pushed : curr.regs.get .rsp - 8#64 = (callLink c.cpu).base := by
    rw [sp, call_link_addr]
    bv_omega
  refine step_at placed live pc (by cases kind <;> decide +kernel)
    (by cases kind <;> decide +kernel) (decode_child kind) (.call _ rfl) ?_ ?_
  · change some ([⟨true, curr.regs.get .rsp - 8#64, 8⟩] : List Crypto.ARM64.Imported.DataAccess) = _
    rw [pushed]
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    have valid := slice_valid (stack c.cpu) 2920 8 c.stackValid (by change 2920 + 8 ≤ 3560; decide) (by decide)
    obtain ⟨j, inside, rfl⟩ := hit
    exact c.writeStack _ (call_is_in_stack c.cpu c.stackValid _
      (Crypto.ARM64.Imported.caller_region_contains_offset (callLink c.cpu) valid j inside))

end Crypto.BlsFp12CyclotomicPow.X86_64
