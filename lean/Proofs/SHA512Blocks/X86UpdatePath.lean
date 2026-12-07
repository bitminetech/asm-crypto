import Proofs.SHA512Blocks.X86UpdateDispatch
import Proofs.SHA512Blocks.X86UpdateTail
import Proofs.SHA512Blocks.X86Subcall

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)

def fullPrepared (s : Cpu) := run fullBuffers (noBlocks s)
def compressorEntry (s : Cpu) := fullEntry (fullPrepared s)
def blockCount (s : Cpu) := (noBlocks s).regs.get .rdx

def afterBlocks (s : Cpu) :=
  if blockCount s = 0#64 then noBlocks s else returned (blockCount s).toNat (compressorEntry s)

structure FullUpdatePlacement (base : Val) (rights : Authority) (s : Cpu) : Prop where
  buffers : RepairedUpdateAccess base rights (noBlocks s) fullBuffers
  arguments : RepairedUpdateAccess base rights (fullPrepared s) fullArgs
  branch : SeedCallPlacement update base rights (fullCall (fullPrepared s)) 173 430#64
  compression : Subcall (compressorEntry s) (blockCount s)

structure UpdatePlacement (base : Val) (rights : Authority) (s : Cpu) (tail : Nat) : Prop where
  save : RepairedUpdateAccess base rights s updateSaveCode
  descriptor : RepairedUpdateAccess base rights (updateSaved s) updateDescriptorCode
  refill : RepairedUpdateAccess base rights (updateDescriptor s) skipRefill
  gate : RepairedUpdateAccess base rights (noRefill s) skipBlocks
  full : blockCount s ≠ 0#64 → FullUpdatePlacement base rights s
  tailCopy : UpdateTailPlacement base rights (afterBlocks s) tail

structure FullUpdatePath (base : Val) (rights : Authority) (s : Cpu) : Prop where
  arguments : RepairedUpdatePath base rights (noBlocks s) (fullCall (fullPrepared s))
  dispatch : MachineSeedCallView seedDecode update base rights (fullCall (fullPrepared s)) (compressorEntry s) 430#64
  compression : ∃ (ops : List Instr) (events : List Event),
    BlockReplay (compressorEntry s).rip (authority (compressorEntry s) (snapshot (compressorEntry s) (blockCount s)))
      (compressorEntry s) ops events (returned (blockCount s).toNat (compressorEntry s))

structure RepairedUpdate (base : Val) (rights : Authority) (s : Cpu) (tail : Nat) : Prop where
  front : RepairedUpdatePath base rights s (noBlocks s)
  blocks : blockCount s ≠ 0#64 → FullUpdatePath base rights s
  close : RepairedUpdatePath base rights (afterBlocks s) (tailReturned (afterBlocks s) tail)

set_option maxRecDepth 8192 in
theorem update_replays {base : Val} {rights : Authority} {s : Cpu} {tail : Nat}
    (inv : UpdatePlacement base rights s tail) : RepairedUpdate base rights s tail := by
  have prepared := (MachineSeedPath.fragment inv.save).trans ((MachineSeedPath.fragment inv.descriptor).trans
    ((MachineSeedPath.fragment inv.refill).trans (MachineSeedPath.fragment inv.gate)))
  refine ⟨prepared, ?_, updateTail_replays inv.tailCopy⟩
  intro nonempty
  have full := inv.full nonempty
  obtain ⟨count, branch⟩ := fullReplay base rights (fullPrepared s) full.arguments full.branch
  have path := (MachineSeedPath.fragment full.buffers).trans count
  have same : CompressionPublicMatch (compressorEntry s) (compressorEntry s) := by
    constructor <;> first | rfl | (constructor <;> rfl) | (intro; rfl)
  obtain ⟨steps, events, compression, _, _⟩ := full.compression.publicTrace full.compression same rfl
  exact ⟨path, branch, ⟨steps, events, compression⟩⟩

end Crypto.SHA512Blocks.X86_64.Caller
