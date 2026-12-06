import Proofs.KzgShiftVals.X86Fragments
import Proofs.KzgShiftVals.X86Product

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)

inductive Site
  | value | power

def Site.offset : Site → Nat
  | .value => x86ValueCall
  | .power => x86PowerCall

def Site.call (site : Site) : Instr := nearCall site.offset


theorem Site.call_target (site : Site) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    s.rip + 5#64 + BitVec.ofInt 64 (x86MultiplyDelta - site.offset - 5) = multiplyBase base := by
  rw [pc, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
  cases site <;> rfl

theorem Site.call_replay (site : Site) {base : Val} {authority : Authority} {s : Cpu}
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (stackWrite : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ authority.writable p) :
    LinkedReplay base authority s [(s.rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step site.call s) := by
  apply wrapper_step image rights pc live (by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) (.directCall _)
  intro a mem p point
  obtain rfl := List.mem_singleton.mp mem
  exact stackWrite p point

theorem Site.call_result (site : Site) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (multiplyBase base) = true) :
    let t := step site.call s
    t.rip = multiplyBase base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  have siteTarget := site.call_target pc
  dsimp only [Site.call, nearCall]
  rw [step_call_rel _ live (siteTarget.symm ▸ target)]
  simp [siteTarget, Cpu.setRip, Cpu.setReg, live]

end Crypto.Kzg.ShiftVals.X86_64
