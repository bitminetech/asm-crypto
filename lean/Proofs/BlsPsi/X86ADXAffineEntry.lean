import Proofs.BlsPsi.X86ADXThroughMask
import Proofs.BlsPsi.X86ADXArguments

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

def affineReady (s : Cpu) := execute affineArgs (maskedCPU s)
def affineCPU (base : Val) (s : Cpu) := Child.affine.enter base (affineReady s)
def affineTrace (s : Cpu) : List Event :=
  maskedTrace s ++ localTrace affineArgs (maskedCPU s) ++
    [(s.rip+137#64,Child.affine.call,[⟨true,s.regs.get .rsp-344#64-8#64,8⟩])]

theorem stack_slot_write {base : Val} (c : Invocation base) (p : Val)
    (byte : DataByte ⟨true,c.cpu.regs.get .rsp-344#64-8#64,8⟩ p) :
    canonical p = true ∧ c.authority.writable p := by
  obtain ⟨i,within,rfl⟩ := byte
  change i < 8 at within
  rw [← callSlot_start]
  have valid : (callSlot c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide)
  exact c.writeStack _ (regionSlice_inside _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide) _
    (caller_region_contains_offset _ valid _ within))

theorem through_affine_setup {base : Val} (c : Invocation base) :
    LinkedReplay (wrapper base) c.authority c.cpu (affineTrace c.cpu) (affineCPU base c.cpu) := by
  have first := through_mask c
  have after := mask_head c.cpu c.live
  have before : (maskedCPU c.cpu).rip = base+129#64 := after.pc.trans (congrArg (· + 129#64) c.pc)
  have data : DataGrants c.authority affineArgs (maskedCPU c.cpu) :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have facts := affine_arguments (maskedCPU c.cpu) after.live
  have loaded := first.keeps_code (c.rights .wrapper) (c.loaded .wrapper)
  have args := walk_local affine_args_code (by decide +kernel) before loaded (c.rights .wrapper) data facts.1.live
  have localPC : (affineReady c.cpu).rip = c.cpu.rip+137#64 := by
    exact facts.1.pc.trans (by rw [after.pc,BitVec.add_assoc]; rfl)
  have localSP : (affineReady c.cpu).regs.get .rsp = c.cpu.regs.get .rsp-344#64 :=
    facts.1.stack.trans after.stack
  have safe (p : Val) (inside : DataByte ⟨true,(affineReady c.cpu).regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [localSP] at inside
    exact stack_slot_write c p inside
  have entered := child_replay .affine (localPC.trans (congrArg (· + 137#64) c.pc)) facts.1.live
    (args.keeps_code (c.rights .wrapper) loaded) (c.rights .wrapper) (c.targets .affine) safe
  rw [localPC,localSP] at entered
  simpa only [affineTrace,List.append_assoc] using first.append (args.append entered)

end Crypto.BlsPsi.X86_64.ADX
