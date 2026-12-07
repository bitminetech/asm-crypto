import Proofs.SHA512Blocks.X86CallerHandoff
import Proofs.SHA512Block.X86SeedDirectCall

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.Baseline (Authority)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath MachineSeedCallView
  SeedCallPlacement machineSeedCall_replays seedCall seedDecode)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.SHA512CallerRebindImage.X86_64 (final)

def shortArgs := [storeCount (.imm 1), pointCount]
def shortTarget := seedCall 120#64

set_option maxRecDepth 8192 in
theorem shortDecode :
    decodeAt seedDecode final 152 = some (storeCount (.imm 1)) ∧
    decodeAt seedDecode final 160 = some pointCount ∧
    decodeAt seedDecode final 163 = some shortTarget := by
  decide +kernel

def shortCall (s : Cpu) := run shortArgs s
def shortEntry (s : Cpu) := step shortTarget (shortCall s)

theorem shortReplay (base : Val) (authority : Authority) (s : Cpu)
    (arguments : MachineSeedAccess seedDecode final base authority s shortArgs)
    (branch : SeedCallPlacement final base authority (shortCall s) 163 120#64) :
    MachineSeedPath seedDecode final base authority s (shortCall s) ∧
    MachineSeedCallView seedDecode final base authority (shortCall s) (shortEntry s) 120#64 := by
  exact ⟨MachineSeedPath.fragment arguments,
    machineSeedCall_replays seedDecode final base authority _ 163 120#64 (by decide) shortDecode.2.2 branch⟩

theorem preserves_countWord (s : Cpu) (count displacement : Val)
    (atStack : s.regs.get .rdx = s.regs.get .rsp)
    (v : s.mem.readSize .q (s.regs.get .rdx) = count)
    (live : s.ms = none) (target : canonical (s.rip + 5#64 + displacement) = true) :
    let out := step (seedCall displacement) s
    out.regs.get .rdx = s.regs.get .rsp ∧ out.mem.readSize .q (out.regs.get .rdx) = count := by
  let out := step (seedCall displacement) s
  have called := Crypto.HMACSHA256.X86_64.direct_call s displacement live target
  have pointer : out.regs.get .rdx = s.regs.get .rdx := by
    change (step (seedCall displacement) s).regs.get .rdx = _
    change (step ⟨.call (.rel displacement), 5⟩ s).regs.get .rdx = _
    rw [called]
    simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  refine ⟨pointer.trans atStack, ?_⟩
  rw [pointer]
  trans s.mem.readSize .q (s.regs.get .rdx)
  · have memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
      change (step ⟨.call (.rel displacement), 5⟩ s).mem = _
      rw [called]
      rfl
    rw [memory, atStack]
    simp only [Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_write64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply Crypto.ARM64.Imported.write64_cells_outside
    have delta : (s.regs.get .rsp + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat = j.val + 8 := by
      have exactOffset : s.regs.get .rsp + BitVec.ofNat 64 j.val =
          (s.regs.get .rsp - 8#64) + BitVec.ofNat 64 (j.val + 8) := by
        rw [BitVec.ofNat_add]
        bv_omega
      rw [exactOffset, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
    rw [delta]
    omega
  · exact v

theorem shortCount (s : Cpu) (live : s.ms = none)
    (target : canonical ((shortCall s).rip + 5#64 + 120#64) = true) :
    (shortEntry s).regs.get .rdx = s.regs.get .rsp ∧
    (shortEntry s).mem.readSize .q ((shortEntry s).regs.get .rdx) = 1#64 := by
  have args := singleton_count_prepared s live
  have keeps := preserves_countWord (shortCall s) 1#64 120#64 (args.1.trans args.2.2.1.symm)
    args.2.1 args.2.2.2 target
  exact ⟨keeps.1.trans args.2.2.1, keeps.2⟩

end Crypto.SHA512Blocks.X86_64.Caller
