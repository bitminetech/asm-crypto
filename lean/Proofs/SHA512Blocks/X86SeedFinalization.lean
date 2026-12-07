import Proofs.SHA512Blocks.X86FinalPrelude
import Proofs.SHA512Blocks.X86Subcall
import Proofs.SHA512Block.X86SeedDigestReference

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (BlockReplay SeedCallPlacement MachineSeedCallView
  MachineSeedPath MachineSeedAccess seedDecode finalEmitCode finalRestoreCode finalEmit_reference digestAddress)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.Reference.SHA512Block (State Word compress initial seedBlock hashSeed)
open Crypto.SHA512Block.X86_64 (inputHash hashAddress)

def seedCallEntry (s : Cpu) := shortEntry (pointData s)
def seedCompressed (s : Cpu) := returned 1 (seedCallEntry s)
def seedEmitted (s : Cpu) := run finalEmitCode (seedCompressed s)
def seedReturned (s : Cpu) := run finalRestoreCode (seedEmitted s)

structure FixedFinalPlacement (base : Val) (rights : Authority) (s : Cpu) : Prop where
  prelude : FixedFinalPrelude base rights s
  args : RepairedFinalAccess base rights (pointData s) shortArgs
  branch : SeedCallPlacement final base rights (shortCall (pointData s)) 163 120#64
  compressor : Subcall (seedCallEntry s) 1#64
  digest : RepairedFinalAccess base rights (seedCompressed s) finalEmitCode
  restore : RepairedFinalAccess base rights (seedEmitted s) finalRestoreCode

structure FixedFinalPath (base : Val) (rights : Authority) (s : Cpu) : Prop where
  front : RepairedFinalPath base rights s (shortCall (pointData s))
  call : MachineSeedCallView seedDecode final base rights (shortCall (pointData s)) (seedCallEntry s) 120#64
  body : ∃ ops events, BlockReplay (seedCallEntry s).rip (authority (seedCallEntry s) (snapshot (seedCallEntry s) 1#64))
    (seedCallEntry s) ops events (seedCompressed s)
  resumes : (seedCompressed s).rip = base + 168#64
  finish : RepairedFinalPath base rights (seedCompressed s) (seedReturned s)

set_option maxRecDepth 8192 in
theorem fixedFinal_replays {base : Val} {rights : Authority} {s : Cpu}
    (inv : FixedFinalPlacement base rights s) : FixedFinalPath base rights s := by
  have prelude := prelude_replays inv.prelude
  obtain ⟨args, call⟩ := shortReplay base rights (pointData s) inv.args inv.branch
  obtain ⟨ops, events, run, _, _⟩ := inv.compressor.publicTrace inv.compressor
    ⟨by constructor <;> rfl, rfl⟩ rfl
  have result := inv.compressor.result
  have link : (seedCallEntry s).mem.readSize .q ((seedCallEntry s).regs.get .rsp) = base + 168#64 := by
    have stored := call.returnWord
    change (seedCallEntry s).mem.readSize .q ((seedCallEntry s).regs.get .rsp) =
      (shortCall (pointData s)).rip + 5#64 at stored
    rw [stored, inv.branch.site, BitVec.add_assoc]
    rfl
  have finish := (MachineSeedPath.fragment inv.digest).trans (MachineSeedPath.fragment inv.restore)
  exact ⟨prelude.trans args, call, ⟨ops, events, run⟩, result.cursor.trans link, finish⟩

set_option maxRecDepth 8192 in
theorem emitted_reference {base : Val} {rights : Authority} {s : Cpu} (seed : Vector UInt8 32)
    (inv : FixedFinalPlacement base rights s)
    (block : argumentBlocks (snapshot (seedCallEntry s) 1#64) = [seedBlock seed])
    (iv : inputHash (seedCallEntry s) = initial)
    (context : (seedCompressed s).regs.get .rbx = hashAddress (seedCallEntry s))
    (separate : ∀ i j : Fin 8, 64 ≤
      (digestAddress (seedCompressed s) i.val + BitVec.ofNat 64 j.val - (seedCompressed s).regs.get .rbp).toNat)
    (i : Fin 64) :
    (seedEmitted s).mem.read ((seedCompressed s).regs.get .rbp + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec := by
  have result := inv.compressor.result
  apply finalEmit_reference (seedCompressed s) result.live separate (compress (seedBlock seed) initial)
  intro j
  have value := result.digest j
  rw [block, iv] at value
  rw [digestAddress, context]
  exact value

end Crypto.SHA512Blocks.X86_64.Caller
