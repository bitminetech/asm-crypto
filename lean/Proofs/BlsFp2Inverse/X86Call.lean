import Proofs.BlsFp2Inverse.X86Fragments

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def actualEntry (fast : Bool) (site : Site) (base : Val) (s : Cpu) := entered fast site base (actualArgs site s)

theorem argument_grants (a : Authority) (site : Site) (s : Cpu) :
    DataGrants a (arguments site) s := by
  cases site <;>
    first
    | exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩
    | exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

theorem argument_pc (site : Site) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset site)) :
    (actualArgs site s).rip = base + BitVec.ofNat 64 site.x86Offset := by
  rw [(arguments_effect site s live).pc, pc, BitVec.add_assoc]
  cases site <;> rfl

theorem call_stack {base : Val} (c : Invocation fast base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).temporary) (p : Val)
    (accessed : DataByte (callAccess s) p) :
    canonical p = true ∧ c.authority.writable p := by
  have returnBase : (nestedReturn c.cpu).base = s.regs.get .rsp - 8#64 := by
    unfold nestedReturn frame
    rw [stackRegion_slice _ _ _ _ (by decide), sp]
    change c.cpu.regs.get .rsp - 160#64 = c.cpu.regs.get .rsp - 152#64 - 8#64
    rw [BitVec.sub_sub]
    rfl
  have fits : 1000 + 8 ≤ (frame c.cpu).bytes := by change 1000 + 8 ≤ 1160; decide
  have valid := regionSlice_valid (frame c.cpu) 1000 8 (frame_valid c) fits
  have room : (nestedReturn c.cpu).Contains p := by
    obtain ⟨i, n, rfl⟩ := accessed
    change (nestedReturn c.cpu).Contains ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 i)
    rw [← returnBase]
    exact caller_region_contains_offset _ valid i n
  exact c.writeStack _ (regionSlice_inside _ _ _ (frame_valid c) fits _ room)

theorem prepare {base : Val} (c : Invocation fast base) (site : Site) {s : Cpu}
    (image : loaded (codeBytes fast .wrapper) base s) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset site))
    (sp : s.regs.get .rsp = (layout c.cpu).temporary) :
    ∃ events, Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base c.authority s (arguments site)
      events (actualArgs site s) ∧
      LinkedReplay (family fast base) c.authority s
        (events ++ [((actualArgs site s).rip, callFor fast site, [callAccess (actualArgs site s)])])
        (actualEntry fast site base s) := by
  have h := arguments_effect site s live
  obtain ⟨events, aux, args⟩ := wrapper_fragment (argument_fragment site) pc image
    (c.codeRights .wrapper) (argument_grants c.authority site s) h.live
  have images : loaded (codeBytes fast .wrapper) base (actualArgs site s) := by
    unfold loaded at image ⊢
    rw [h.memory]
    exact image
  have callRun := enter_site site images (c.codeRights .wrapper)
    (argument_pc site base s live pc) h.live (c.canonicalCallee site)
    (call_stack c (h.stack.trans sp))
  exact ⟨events, aux, args.append callRun⟩

end Crypto.BlsFp2Inverse.X86_64
