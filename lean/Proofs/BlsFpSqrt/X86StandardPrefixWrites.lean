import Proofs.BlsFpSqrt.X86StandardReadOnly
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append push_grants callerEnter)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X25519.Mul.X86_64 (publicEvents)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def stackAuthority {fast : Bool} {base : Val} (c : Invocation fast base) : Authority :=
  { c.authority with writable := fun p => c.authority.writable p ∧ (frame c.cpu).Contains p }

private theorem stack_grants {fast : Bool} {base : Val} (c : Invocation fast base) : DataGrants (stackAuthority c) entry c.cpu := by
  rw [entry, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.active ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have dst : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (1088 - i + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 1096#64 + BitVec.ofNat 64 (1088 - i + j)
      apply BitVec.eq_of_toNat_eq
      have below := c.stackAvailable
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [dst]
    have owned := caller_region_contains_offset _ c.frame_valid (1088 - i + j) (by change _ < 1096; omega)
    exact ⟨(c.stackWrite _ owned).1, (c.stackWrite _ owned).2, owned⟩
  · repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

theorem entry_no_output {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∀ e ∈ publicEvents entry c.cpu, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  have code : Crypto.Poly1305.X86_64.CodeAuthority (instructions fast) base (stackAuthority c) :=
    ⟨(c.codeRights .sqrt).code, fun p own write => (c.codeRights .sqrt).separate p own write.1⟩
  have start : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have walk := replay_fragment_events (spans_checked fast).1 start (c.loaded .sqrt) code (stack_grants c) (prepare c.cpu c.active).live
  have authority : ScopedAuthority (stackScope fast base c.cpu) (stackAuthority c) :=
    ⟨fun p h => .inl (c.permissions.read p h), fun _ h => h.2, fun p h => .inl (c.permissions.exec p h)⟩
  intro e found p output writing
  exact c.stackOutput p ⟨(walk.borrowed authority e found).2.1 p writing, output⟩

theorem call_no_output {fast : Bool} {base : Val} (c : Invocation fast base) (site : Site) (s : Cpu)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64) :
    ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess (callEvents fast site s).1 (callEvents fast site s).2.1 (callEvents fast site s).2.2).writes p := by
  intro p output writing
  obtain ⟨a, hit, _, i, fits, eq⟩ := writing
  simp only [callEvents, List.mem_singleton] at hit
  subst a
  have link : innerStack s = (innerReturn c.cpu).base := by
    rw [innerStack, stack, inner_address, BitVec.sub_sub]
    rfl
  have inLink : (innerReturn c.cpu).Contains p := by
    rw [eq, link]
    exact caller_region_contains_offset _ (inner_valid c) i fits
  exact c.stackOutput p ⟨inner_in_frame c inLink, output⟩
end Crypto.BlsFpSqrt.X86_64.Standard
