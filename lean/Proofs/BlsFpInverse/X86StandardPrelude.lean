import Proofs.BlsFpInverse.X86StandardFragments
import Proofs.Poly1305.X86MacStart

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (push_grants callerEnter)
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)

def innerReturn (s : Cpu) : Region := regionSlice (frame s) 936 8

theorem inner_valid {fast : Bool} {base : Val} (c : Invocation fast base) :
    (innerReturn c.cpu).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 936 + 8 ≤ 1000; decide)

theorem inner_in_frame {fast : Bool} {base : Val} (c : Invocation fast base) {p : Val}
    (h : (innerReturn c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 936 + 8 ≤ 1000; decide) _ h

theorem inner_address (s : Cpu) : (innerReturn s).base = s.regs.get .rsp - 64#64 := by
  change s.regs.get .rsp - 1000#64 + 936#64 = s.regs.get .rsp - 64#64
  bv_omega

theorem entry_grants {fast : Bool} {base : Val} (c : Invocation fast base) : DataGrants c.authority entry c.cpu := by
  rw [entry, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨grants_of_ordinary (push_grants _ _ _ c.active ?_), ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have dst : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (992 - i + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 1000#64 + BitVec.ofNat 64 (992 - i + j)
      apply BitVec.eq_of_toNat_eq
      have below := c.stackAvailable
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [dst]
    exact c.stackWrite _ (caller_region_contains_offset _ c.frame_valid _ (by change _ < 1000; omega))
  · repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

theorem entry_replay {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ events, WrapperReplay fast base c.authority c.cpu events (entered c.cpu) := by
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact replay_fragment (entry_span fast) start (c.loaded .inverse) (c.codeRights .inverse) (entry_grants c)
    (prepare c.cpu c.active).live

set_option maxRecDepth 16000 in
private theorem call_bound (fast : Bool) : ∀ site : Site, siteOffset site + 5 ≤ byteLength (instructions fast) := by
  cases fast <;> decide +kernel

theorem call_grants {fast : Bool} {base : Val} (c : Invocation fast base) (site : Site) {s : Cpu}
    (pc : s.rip = callAddress base site) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    PermittedAccesses c.authority s (call fast site) [⟨true, innerStack s, 8⟩] := by
  constructor
  · rintro _ ⟨i, fits, rfl⟩
    change i < 5 at fits
    rw [pc, callAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (c.codeRights .inverse).code _ (by
      change siteOffset site + i < byteLength (instructions fast)
      have bound := call_bound fast site
      omega)
  · rintro access member _ ⟨i, fits, eq⟩
    obtain rfl := List.mem_singleton.mp member
    subst_vars
    have link : innerStack s = (innerReturn c.cpu).base := by
      rw [innerStack, stack, inner_address, BitVec.sub_sub]
      rfl
    change i < 8 at fits
    change canonical (innerStack s + BitVec.ofNat 64 i) = true ∧
      c.authority.writable (innerStack s + BitVec.ofNat 64 i)
    rw [link]
    exact c.stackWrite _ (inner_in_frame c (caller_region_contains_offset _ (inner_valid c) i fits))

theorem call_replay {fast : Bool} {base : Val} (c : Invocation fast base) (site : Site) {s : Cpu}
    (pc : s.rip = callAddress base site) (active : s.ms = none)
    (target : canonical (calleeBase fast base site) = true)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    WrapperReplay fast base c.authority s [callEvents fast site s] (entryState fast base site s) := by
  have access : accesses s (call fast site) = some [⟨true, innerStack s, 8⟩] := rfl
  have run : WrapperReplay fast base c.authority s [callEvents fast site s] (step (call fast site) s) :=
    .step active (fetch_call site pc code) (.ordinary (call_form fast site)) access
      (call_grants c site pc stack) (.nil _)
  simpa only [call_effect fast site pc active target] using run

theorem power_prelude {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ events, WrapperReplay fast base c.authority c.cpu events (entryState fast base 0 (entered c.cpu)) := by
  obtain ⟨events, entry⟩ := entry_replay c
  have ready := prepare c.cpu c.active
  have site : (entered c.cpu).rip = callAddress base 0 := by
    rw [ready.pc, c.pc]
    rfl
  have exactTarget : canonical (calleeBase fast base 0) = true := c.canonicalPower
  exact ⟨_, entry.append (call_replay c 0 site ready.live exactTarget
    (entry.keeps_code (c.codeRights .inverse) (c.loaded .inverse)) ready.stack)⟩

end Crypto.BlsFpInverse.X86_64.Standard
