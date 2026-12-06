import Proofs.Ed25519ScalarReduce.X86Linked

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset DataAccess)
open Crypto.X86_64 (Event DataByte read64_write64)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)
open Crypto.SHA512Block.X86_64 (seedCall seedDecode)
open Crypto.Keccak256 (byteLength)

inductive Site where
  | lowerProduct | upperProduct | sum | standardProduct

def Site.offset : Site → Nat
  | .lowerProduct => 112
  | .upperProduct => 134
  | .sum => 155
  | .standardProduct => 210

def Site.callee : Site → Text
  | .sum => .addition
  | _ => .multiply

def Site.displacement (site : Site) : Val :=
  site.callee.address 0 - BitVec.ofNat 64 (site.offset + 5)

def Site.called (site : Site) (base : Val) (s : Cpu) : Cpu :=
  (s.push .q (s.rip + 5)).setRip (site.callee.address base)

def Site.event (site : Site) (s : Cpu) : Event :=
  (s.rip, seedCall site.displacement, [⟨true, s.regs.get .rsp - 8, 8⟩])

theorem Site.decode (site : Site) :
    decodeAt Text.entry.decoder image site.offset = some (seedCall site.displacement) := by
  cases site <;> decide +kernel

theorem Site.within (site : Site) : site.offset + 5 ≤ byteLength image := by
  cases site <;> decide +kernel

theorem Site.address (site : Site) (base : Val) :
    base + BitVec.ofNat 64 site.offset + 5#64 + site.displacement = site.callee.address base := by
  cases site <;> simp [Site.offset, Site.callee, Site.displacement, Text.address, mulDelta, addDelta] <;> bv_omega

theorem Invocation.call_target {base : Val} (call : Invocation base) (site : Site) :
    canonical (site.callee.address base) = true := by
  have nonempty : 0 < (site.callee.region base).bytes := by
    change 0 < byteLength site.callee.bytes
    cases site <;> decide +kernel
  have inside := caller_region_contains_offset _ (call.codeValid site.callee) 0 nonempty
  exact (call.codeAccess site.callee _ (by
    simpa only [Text.region, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using inside)).1

theorem Invocation.call_access {base : Val} (call : Invocation base) (site : Site) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sp : s.regs.get .rsp = call.cpu.regs.get .rsp - 184#64) :
    PermittedAccesses call.authority s (seedCall site.displacement) [⟨true, s.regs.get .rsp - 8, 8⟩] := by
  constructor
  · rintro p ⟨j, bound, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (call.code_rights .entry).code (site.offset + j) (by
      change site.offset + j < byteLength image
      have extent := site.within
      change j < 5 at bound
      omega)
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    rcases hit with ⟨j, bound, rfl⟩
    have eq : s.regs.get .rsp - 8#64 = (scratchRegion call.cpu).base + BitVec.ofNat 64 48 := by
      rw [sp]
      change call.cpu.regs.get .rsp - 184#64 - 8#64 = call.cpu.regs.get .rsp - 240#64 + 48#64
      bv_omega
    have address : (s.regs.get .rsp - 8#64) + BitVec.ofNat 64 j =
        (scratchRegion call.cpu).base + BitVec.ofNat 64 (48 + j) := by
      rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    change canonical ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 j) = true ∧
      call.authority.writable ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 j)
    rw [address]
    exact call.scratchWrite _ (caller_region_contains_offset _ call.scratch.extent _ (by
      change 48 + j < 240
      change j < 8 at bound
      omega))

theorem Invocation.call_path {base : Val} (call : Invocation base) (site : Site) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (sp : s.regs.get .rsp = call.cpu.regs.get .rsp - 184#64)
    (live : s.ms = none) (code : loaded image base s) :
    LinkedRun base call.authority s [site.event s] (site.called base s) := by
  have fits : site.offset < 2 ^ 64 := by cases site <;> decide
  have fetched := fetch_loaded code pc fits site.decode
  have target : s.rip + 5#64 + site.displacement = site.callee.address base := pc ▸ site.address base
  have pushed : step (seedCall site.displacement) s = site.called base s := by
    rw [show step (seedCall site.displacement) s = _ from direct_call s site.displacement live
      (target ▸ call.call_target site)]
    change (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + site.displacement) = _
    rw [target]
    rfl
  rw [← pushed]
  exact .step (r := Text.entry) live fetched (.call _) rfl (call.call_access site s pc sp) (.nil _)

theorem Site.call_state (site : Site) (base : Val) (s : Cpu) :
    let out := site.called base s
    out.regs.get .rsp = s.regs.get .rsp - 8 ∧
    (∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5) ∧
    out.rip = site.callee.address base ∧ out.ms = s.ms := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp [Site.called, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_same]
  · intro r diff
    simp only [Site.called, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Value.writeView_q]
    exact Regs.get_set_ne _ _ _ _ diff.symm

theorem Site.resume_word (site : Site) (base : Val) (s : Cpu) :
    let out := site.called base s
    out.mem.readSize .q (out.regs.get .rsp) = s.rip + 5 := by
  change (site.called base s).mem.readSize .q ((site.called base s).regs.get .rsp) = s.rip + 5
  rw [(site.call_state base s).1, (site.call_state base s).2.2.1]
  exact read64_write64 _ _ _

end Crypto.Ed25519.ScalarReduce.X86_64
