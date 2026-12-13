import Proofs.KzgShiftVals.X86Child
import Proofs.KzgShiftVals.X86ArgumentPath
import Proofs.KzgFrInverse.X86ProductTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion scratchRegion DataPermitted observe)
open Crypto.Kzg.FrInverse.X86_64 (ProductAreas)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open EthLib.Cryptography.Bls (Fr)

def Site.start : Site → Nat
  | .value => 0x48
  | .power => 0x7f

def Site.args : Site → Cpu → Cpu
  | .value => valueArguments
  | .power => powerArguments

def Site.dest (site : Site) (s : Cpu) : Val :=
  match site with
  | .value => (s.regs.get .r13 <<< 5) + s.regs.get .rbx
  | .power => s.regs.get .rsp

def Site.right (site : Site) (s : Cpu) : Val :=
  match site with
  | .value => s.regs.get .rsp
  | .power => s.regs.get .r12

theorem Site.arguments (site : Site) (s : Cpu) (live : s.ms = none) :
    ∃ width, Arguments s (site.args s) (s.regs.get .rsp + 32#64) (site.dest s) (site.right s) width ∧
      site.start + width = site.offset := by
  cases site
  · exact ⟨19, value_fields s live, rfl⟩
  · exact ⟨13, power_fields s live, rfl⟩

def Site.argEvents : Site → Cpu → List Event
  | .value => valueEvents
  | .power => wrapperEvents powerOperands

theorem Site.arguments_replay (site : Site) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority) :
    LinkedReplay base authority s (site.argEvents s) (site.args s) := by
  cases site
  · exact value_replay pc live image rights
  · exact power_replay pc live image rights

def Site.called (site : Site) (s : Cpu) := step site.call (site.args s)

theorem Site.call_state (site : Site) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (target : canonical (multiplyBase base) = true) :
    site.called s = { site.args s with
      rip := multiplyBase base
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))
      regs := (site.args s).regs.set .rsp (s.regs.get .rsp - 8#64) } := by
  obtain ⟨width, ready, exactSite⟩ := site.arguments s live
  have atCall : (site.args s).rip = base + BitVec.ofNat 64 site.offset := by
    rw [ready.rip, pc, BitVec.add_assoc, ← BitVec.ofNat_add, exactSite]
  have jump := site.call_target atCall
  have link : (site.args s).rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 5) := by
    rw [atCall, BitVec.ofNat_add, BitVec.add_assoc]
  rw [Site.called, Site.call, nearCall, step_call_rel _ ready.live (jump.symm ▸ target), jump, link,
    ready.stack, ready.memory]
  rfl

def Site.callEvents (site : Site) (s : Cpu) : List Event :=
  site.argEvents s ++ [((site.args s).rip, site.call, [⟨true, (site.args s).regs.get .rsp - 8#64, 8⟩])]

theorem Site.call_path (site : Site) {base : Val} (c : Invocation base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (sp : s.regs.get .rsp = (powerArea c.cpu).base)
    (image : loaded x86Instructions base s) :
    LinkedReplay base c.authority s (site.callEvents s) (site.called s) := by
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have pre := site.arguments_replay pc live image rights
  obtain ⟨width, ready, exactSite⟩ := site.arguments s live
  have atCall : (site.args s).rip = base + BitVec.ofNat 64 site.offset := by
    rw [ready.rip, pc, BitVec.add_assoc, ← BitVec.ofNat_add, exactSite]
  have g : DataPermitted c.authority ⟨true, (site.args s).regs.get .rsp - 8#64, 8⟩ := by
    rw [ready.stack, sp]
    have p : (powerArea c.cpu).base - 8#64 = (stackArea c.cpu).base + BitVec.ofNat 64 40 := by
      change c.cpu.regs.get .rsp - 120#64 - 8#64 = c.cpu.regs.get .rsp - 168#64 + 40#64
      rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [p]
    exact stack_data c true 40 8 (by decide)
  have call := site.call_replay (pre.keeps_code rights image) rights atCall ready.live g
  exact pre.append call

theorem call_frame (m : Mem) (link : Region) (valid : link.Valid) (bytes : link.bytes = 8) (returnPC : Val) :
    MemoryFrame m (m.writeSize .q link.base returnPC) link.Contains := by
  intro p h
  have distance := caller_outside_delta link valid p h
  rw [bytes] at distance
  rw [byteView_write64]
  exact write64_cells_outside _ _ _ _ distance

end Crypto.Kzg.ShiftVals.X86_64
