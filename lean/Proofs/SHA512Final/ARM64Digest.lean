import Proofs.SHA512Final.ARM64LastBlock

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read
  caller_region_write runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.ARM64 (DigestOutputGrant FinalReplay)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (length_effect)

structure OutputEntry (base : Word) (s : Arm64.State) (input : Input) : Prop
    extends BorrowEntry base s input where
  digestValid : (digestRegion s).Valid
  digestState : (digestRegion s).Disjoint (stateRegion s)
  digestStack : (digestRegion s).Disjoint (stackRegion s)
  digestWrite : ∀ p, (digestRegion s).Contains p → s.mem.canWrite p 1 = true

def digestSite (s : Arm64.State) (input : Input) :=
  digestStart (paddedFinal s input.count)

structure DigestSite (base : Word) (s t : Arm64.State) : Prop where
  path : LinkedPath s t
  pc : t.pc = base + 464#64 + 172#64
  live : t.status = .Running
  text : (final (base + 464#64)).CodeLoaded t.mem
  stack : t.sp = s.sp - 96#64
  state : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  grant : DigestOutputGrant t

private theorem resetChecked : checkStraightLine final 168 digestReset = true := by decide +kernel
private theorem resetShape (s : Arm64.State) :
    (runDecoded digestReset s).sp = s.sp ∧ (runDecoded digestReset s).status = s.status ∧
      (runDecoded digestReset s).readReg64 .x10 = 0#64 := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem digest_site {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input) :
    DigestSite base s (digestSite s input) := by
  let padded := paddedFinal s input.count
  let next := lastEntry s input
  let back := shortReturned padded
  let out := digestSite s input
  have preparation := preparation_grants entry.toBorrowEntry tail
  have state := length_state entry.toBorrowEntry tail
  have len := length_effect (beforeLength s input.count) input.count preparation.encode
  obtain ⟨_, padPC, _, _⟩ := finalPreparation_replays s preparation entry.pc entry.text entry.live
  obtain ⟨site, admitted⟩ := last_block entry.toBorrowEntry tail
  have effect := shortEntry_effect padded padPC
  have agreement : PubliclyAgrees next next := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, replay, _, forms, _⟩ := admitted.publicTrace admitted agreement
  have through : LinkedPath s back := site.path.trans (LinkedPath.from replay (linkLocal forms))
  obtain ⟨events, done⟩ := through
  have result := admitted.result
  have pc : back.pc = base + 464#64 + 168#64 := result.returns.trans effect.link
  have live : back.status = .Running := result.running.trans site.live
  have mapped : (final (base + 464#64)).CodeLoaded back.mem := done.keepsCode entry.text
  have awake : (runDecoded digestReset back).status = .Running := (resetShape back).2.1.trans live
  have reset : FinalReplay Crypto.SHA512CallerRebindImage.ARM64.final (base + 464#64) back out :=
    FinalReplay.fragment (off := 168) (code := digestReset) resetChecked pc mapped awake
  have text := reset.keepCode mapped
  obtain ⟨_, _, native, resetForms⟩ := reset
  obtain ⟨finalEvents, finalPath⟩ := (show LinkedPath s back from ⟨events, done⟩).trans
    (LinkedPath.from native (linkLocal resetForms))
  have pointers := digestStart_pointers padded padPC admitted
  have context : out.readReg64 .x19 = s.readReg64 .x0 := pointers.1.trans site.context
  have target : out.readReg64 .x20 = s.readReg64 .x1 :=
    pointers.2.trans (len.output.trans state.digest)
  have readyStack : back.sp = next.sp := result.stack
  refine ⟨⟨finalEvents, finalPath⟩, digestStart_pc padded padPC admitted,
    (resetShape back).2.1.trans live, text, (resetShape back).1.trans (readyStack.trans site.stack),
    context, target, ⟨(resetShape back).2.2, ?_, ?_, ?_⟩⟩
  · intro i
    rw [context]
    exact finalPath.keepsReadable _ _ (caller_region_read s.mem (stateRegion s) entry.stateValid
      entry.stateRead (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 200; have := i.isLt; omega))
  · intro i
    rw [target]
    exact finalPath.keepsWritable _ _ (caller_region_write s.mem (digestRegion s) entry.digestValid
      entry.digestWrite (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega))
  · intro i j
    rw [context, target, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val + j.val)
    have inState : (stateRegion s).Contains p := caller_region_contains_offset _ entry.stateValid _
      (by change 8 * i.val + j.val < 200; have := i.isLt; have := j.isLt; omega)
    exact caller_outside_delta (digestRegion s) entry.digestValid p (fun inside => entry.digestState p ⟨inside, inState⟩)

end Crypto.SHA512Final.ARM64
