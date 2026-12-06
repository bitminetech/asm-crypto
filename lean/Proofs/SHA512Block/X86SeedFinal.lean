import Proofs.SHA512Block.X86SeedFinalPrelude
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.SHA512Block.X86OneBlockReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (decodeAt)

def finalCompressed (s : Cpu) := blockReturned (finalBlockEntry s)
def finalDigestStored (s : Cpu) := run finalEmitCode (finalCompressed s)
def finalReturned (s : Cpu) := run finalRestoreCode (finalDigestStored s)

structure SeedFinalPlacement (base : Val) (authority : Authority) (s : Cpu) where
  prelude : SeedFinalPreludePlacement base authority s
  call : SeedCallPlacement finalImage base authority (finalCallSite s) 151 116#64
  compressor : OneBlockPlacement (base + 272#64) authority (finalBlockEntry s)
  data : OneBlockData (finalBlockEntry s)
  link : (blockReturning (finalBlockEntry s)).mem.readSize .q ((finalBlockEntry s).regs.get .rsp) =
    (finalBlockEntry s).mem.readSize .q ((finalBlockEntry s).regs.get .rsp)
  digest : FinalAccess base authority (finalCompressed s) finalEmitCode
  ret : FinalAccess base authority (finalDigestStored s) finalRestoreCode

structure SeedFinalExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  prelude : FinalPath base authority s (finalCallSite s)
  call : SeedCallView finalImage base authority (finalCallSite s) (finalBlockEntry s) 116#64
  blocks : BlockPhase (base + 272#64) authority (finalBlockEntry s) (finalCompressed s)
  returnsFromBlock : (finalCompressed s).rip = base + 156#64
  finish : FinalPath base authority (finalCompressed s) (finalReturned s)

private theorem finalCall_exact :
    decodeAt seedDecode finalImage 151 = some (seedCall 116#64) := wrapper_calls.2.2.2

attribute [local irreducible] blockReturned run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinal_replays (base : Val) (authority : Authority) (s : Cpu) (place : SeedFinalPlacement base authority s) :
    SeedFinalExecution base authority s := by
  have before := finalPrelude_replays base authority s place.prelude
  have linked := seedCall_replays finalImage base authority (finalCallSite s) 151 116#64 (by decide) finalCall_exact place.call
  have block := oneBlock_replays (base + 272#64) authority (finalBlockEntry s) place.compressor
  have returnSite := blockReturned_rip (finalBlockEntry s) place.data place.link
  have resume : (finalCompressed s).rip = base + 156#64 := by
    rw [show (finalCompressed s).rip = _ from returnSite, show (finalBlockEntry s).mem.readSize .q
      ((finalBlockEntry s).regs.get .rsp) = _ from linked.returnWord, place.call.site, BitVec.add_assoc]
    rfl
  have digest := SeedPath.fragment place.digest
  have finished := SeedPath.fragment place.ret
  exact ⟨before, linked, block, resume, digest.trans finished⟩

end Crypto.SHA512Block.X86_64
