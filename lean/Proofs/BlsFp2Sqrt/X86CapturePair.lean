import Proofs.BlsFp2Sqrt.X86Capture
import Proofs.BlsFp2Sqrt.X86ScalarResult

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory savedBase)
open Crypto.ARM64.Imported (caller_outside_delta)


theorem captured_outside {base : Val} (c : Invocation base) (p : Val) (outside : ¬(frame c.cpu).Contains p) :
    (execute capture c.cpu).mem.read p = c.cpu.mem.read p := by
  have room : (savedArea c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1216+48 ≤ 1264; decide)
  have away := caller_outside_delta _ room p (fun h => outside
    (regionSlice_inside _ _ _ (frame_valid c) (by change 1216+48 ≤ 1264; decide) p h))
  have address : (savedArea c.cpu).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 1264#64 + 1216#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  rw [address] at away
  have stable := frame_saved_outside .entry c.cpu p away
  rw [frame_saved_memory] at stable
  rw [(capture_effect c.cpu c.active).memory]
  exact stable

set_option maxRecDepth 18000 in
theorem capture_pair {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    ∃ events, events.length ≤ 10 ∧ LinkedReplay (family base) c.authority c.cpu events (execute capture c.cpu) ∧
      LinkedReplay (family base) d.authority d.cpu events (execute capture d.cpu) ∧
      AtCall c 0 (execute capture c.cpu) ∧ AtCall d 0 (execute capture d.cpu) := by
  have left := capture_path c
  have right := capture_path d
  have fn {k : Invocation base} (path : LinkedReplay (family base) k.authority k.cpu
      (captureTrace base (k.cpu.regs.get .rsp)) (execute capture k.cpu)) : AtCall k 0 (execute capture k.cpu) := by
    have effect := capture_effect k.cpu k.active
    exact ⟨effect.pc.trans (congrArg (·+30#64) k.pc), effect.live, captured_pointers k, (Context.initial k).advance path⟩
  have a := fn left
  have b := fn right
  rw [← same.stack] at right
  exact ⟨_, by change 10 ≤ 10; decide, left, right, a, b⟩

end Crypto.BlsFp2Sqrt.X86_64
