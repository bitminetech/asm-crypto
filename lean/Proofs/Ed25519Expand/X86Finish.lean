import Proofs.Ed25519Expand.X86Child
import Proofs.Ed25519Expand.ReferenceBridge

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry ABI callMemory callScope)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.Ed25519.PublicKey (prunedBytes)
open Crypto.Ed25519.PublicKey.X86_64 (clamp_effect clampedMemory clampOutput fragment_keepsText)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory frame_saved_memory frame_saved_word savedOffset return_run
  restored_stack_and_link restored_register restored_status restored_live)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)

def finished (s : Cpu) := run expandRestore (run expandClamp s)

theorem clamp_control (s : Cpu) (live : s.ms = none) :
    (run expandClamp s).regs = s.regs ∧ (run expandClamp s).rip = s.rip + 11#64 := by
  simp [expandClamp, clampLow, clampLastAnd, clampLastOr, atBase,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, BitVec.add_assoc]

private theorem clamp_keeps (s : Cpu) (live : s.ms = none) (p : Val)
    (lower : p ≠ s.regs.get .rbx) (upper : p ≠ s.regs.get .rbx + 31#64) :
    (run expandClamp s).mem.read p = s.mem.read p := by
  rw [show (run expandClamp s).mem = _ from (clamp_effect s live).memory, clampedMemory, clampOutput,
    Mem.read_write_ne _ _ _ _ upper, Mem.read_write_ne _ _ _ _ upper, Mem.read_write_ne _ _ _ _ lower]

theorem Invocation.outputHeld {base : Val} {windows : LinkProfile} (c : Invocation base windows) {out : Cpu}
    (abi : ABI c.shaEntry out) : out.regs.get .rbx = c.cpu.regs.get .rsi := by
  have moved := call_operands (expandCallSite c.cpu) (hashOffset c.windows - 89#64)
    c.prefix.call.live c.prefix.call.canonical
  exact (abi.saved ⟨0, by decide⟩).trans
    (moved.2.2.2.1.trans (expandPrefix_destinationHeld c.cpu c.live))

private theorem Invocation.returnStack {base : Val} {windows : LinkProfile} (c : Invocation base windows) {out : Cpu}
    (abi : ABI c.shaEntry out) :
    out.regs.get .rsp = c.cpu.regs.get .rsp - 120#64 ∧
    out.regs.get .rsp + 72#64 = savedBase c.cpu ∧
    out.regs.get .rsp + 72#64 + 48#64 = c.cpu.regs.get .rsp := by
  have sp : out.regs.get .rsp = c.cpu.regs.get .rsp - 120#64 := by
    rw [abi.stack, show c.shaEntry.regs.get .rsp = _ from c.shaData.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨sp, ?_, ?_⟩
  · rw [sp, savedBase]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · rw [sp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp

theorem Invocation.savedInFrame {base : Val} {windows : LinkProfile} (c : Invocation base windows) (j : Nat) (fit : j < 48) :
    (regionSlice (frameRegion c.cpu) 1112 48).Contains (savedBase c.cpu + BitVec.ofNat 64 j) := by
  have slice : regionSlice (frameRegion c.cpu) 1112 48 = ⟨savedBase c.cpu, 48⟩ :=
    stackRegion_slice _ _ _ _ (by decide)
  rw [slice]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid
    (by change 1112 + 48 ≤ 1160; decide)) j fit

private theorem Invocation.keepClamp {base : Val} {windows : LinkProfile} (c : Invocation base windows) {p : Val}
    {hashOut : Cpu} (abi : ABI c.shaEntry hashOut) (outside : ¬ (outputRegion c.cpu).Contains p) :
    (run expandClamp hashOut).mem.read p = hashOut.mem.read p := by
  have atDst := c.outputHeld abi
  apply clamp_keeps _ abi.live
  · rw [atDst]
    intro eq
    have hit := caller_region_contains_offset _ c.outputValid 0 (by change 0 < 64; decide)
    exact outside (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq] using hit)
  · rw [atDst]
    intro eq
    exact outside (eq.symm ▸ caller_region_contains_offset _ c.outputValid 31 (by change 31 < 64; decide))

private theorem Invocation.savedByte {base : Val} {windows : LinkProfile} (c : Invocation base windows) {out : Cpu}
    {entry : CallerEntry c.shaBase c.shaEntry (Crypto.SHA512Blocks.X86_64.Caller.seedDescriptor c.seed) 56 c.granted}
    (sha : Crypto.SHA512Blocks.X86_64.Caller.Seed.Result c.shaEntry c.seed entry out) (j : Fin 48)
    (preserved : out.mem.read (savedBase c.cpu + BitVec.ofNat 64 j.val) =
      c.shaEntry.mem.read (savedBase c.cpu + BitVec.ofNat 64 j.val)) :
    (run expandClamp out).mem.read (savedBase c.cpu + BitVec.ofNat 64 j.val) =
      (pushedMemory c.cpu 6).read (savedBase c.cpu + BitVec.ofNat 64 j.val) := by
  have inStack := c.frameSlice 1112 48 (by decide) (c.savedInFrame j.val j.isLt)
  have away : ¬ (outputRegion c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 j.val) :=
    fun h => c.outputFrame _ ⟨h, inStack⟩
  exact (c.keepClamp sha.abi away).trans (preserved.trans
    (expandHashEntry_keepsSavedFrame c.prefix c.snapshot.toExpandDescriptorRead ⟨j.val, by have := j.isLt; omega⟩))

structure Finish {base : Val} {windows : LinkProfile} (c : Invocation base windows) (out : Cpu) : Prop where
  clamp : ExpandAccess c.windows base c.granted out expandClamp
  restore : ExpandAccess c.windows base c.granted (run expandClamp out) expandRestore
  stack : (finished out).regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returnPC : (finished out).rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, (finished out).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : (finished out).regs.get .rax = 0#64
  live : (finished out).ms = none
  scalar : ∀ i : Fin 32, (finished out).mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (reference c.seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, (finished out).mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 (32 + i.val)) =
    (reference c.seed).2[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem Invocation.finish {base : Val} {windows : LinkProfile} (c : Invocation base windows) {out : Cpu} {events}
    {entry : CallerEntry c.shaBase c.shaEntry (Crypto.SHA512Blocks.X86_64.Caller.seedDescriptor c.seed) 56 c.granted}
    (sha : Crypto.SHA512Blocks.X86_64.Caller.Seed.Result c.shaEntry c.seed entry out)
    (through : Replay c.windows base c.granted c.cpu events out)
    (saved : ∀ j : Fin 48, out.mem.read (savedBase c.cpu + BitVec.ofNat 64 j.val) =
      c.shaEntry.mem.read (savedBase c.cpu + BitVec.ofNat 64 j.val)) :
    Finish c out := by
  let clipped := run expandClamp out
  have toDst := c.outputHeld sha.abi
  have stack := c.returnStack sha.abi
  have view := clamp_effect out sha.abi.live
  have control := clamp_control out sha.abi.live
  have clippedSP : clipped.regs.get .rsp = out.regs.get .rsp := view.stack
  have atReturn : out.rip = base + 89#64 := sha.abi.returnPC.trans c.callReturn
  have code : loaded (expandImage c.windows) base out := by
    intro i inside
    have root : (rootImage c.windows base).Contains (base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ c.rootValid i inside
    change UInt8.ofBitVec (out.mem.read _) = _
    rw [through.keepsShared c _ (.inr (.inr (.inl root)))]
    exact c.rootCode i inside
  have dst (j : Nat) (fit : j < 64) :
      (outputRegion c.cpu).Contains (out.regs.get .rbx + BitVec.ofNat 64 j) := by
    rw [toDst]
    exact caller_region_contains_offset _ c.outputValid j fit
  have clamp : ExpandAccess c.windows base c.granted out expandClamp := by
    apply expandClamp_fromMemory
    refine ⟨code, c.codeGrant, atReturn, sha.abi.live, ?_, ?_⟩
    · intro j whereAt
      have inDst := dst j (by rcases whereAt with rfl | rfl <;> decide)
      exact ⟨c.canon _ (.inr (.inl inDst)), .inr (.inl inDst), toDst.symm ▸ c.readClamp j whereAt⟩
    · intro j fit
      exact ⟨c.canon _ (.inr (.inl (dst j (by omega)))), .inl (dst j (by omega))⟩
  have retPC : clipped.rip = base + 100#64 := by
    change (run expandClamp out).rip = _
    rw [control.2, atReturn, BitVec.add_assoc]
    rfl
  have onLink : clipped.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    let p := c.cpu.regs.get .rsp + BitVec.ofNat 64 j
    have link := caller_region_contains_offset _ c.linkValid j fit
    have away : ¬ (outputRegion c.cpu).Contains p := fun h => c.outputLink p ⟨h, link⟩
    exact (c.keepClamp sha.abi away).trans (through.keepsShared c _ (.inr (.inl link)))
  have linkCanonical : canonical (clipped.mem.readSize .q (clipped.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [clippedSP, stack.2.2, onLink]
    exact c.linkCanonical
  have restore : ExpandAccess c.windows base c.granted clipped expandRestore := by
    apply expandReturn_fromMemory
    refine ⟨fragment_keepsText clamp c.codeGrant code, c.codeGrant, retPC, view.live, linkCanonical, ?_⟩
    intro j fit
    rw [clippedSP, stack.2.1]
    by_cases inSave : j < 48
    · have within := c.frameSlice 1112 48 (by decide) (c.savedInFrame j inSave)
      exact ⟨c.canon _ (.inr (.inr within)), .inr (.inr within), c.readFrame _ within⟩
    · have address : savedBase c.cpu + BitVec.ofNat 64 j =
          c.cpu.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
        have delta : j = 48 + (j - 48) := by omega
        conv_lhs => rw [delta, BitVec.ofNat_add, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
      have within := caller_region_contains_offset _ c.linkValid (j - 48) (by change j - 48 < 8; omega)
      rw [address]
      exact ⟨c.canon _ (.inl (.inr (.inl within))), .inl (.inr (.inl within)), c.readLink _ within⟩
  have returned := return_run clipped 72#64 4 view.live linkCanonical
  have finalLink := restored_stack_and_link clipped 72#64 4
  have finalMem : (finished out).mem = clipped.mem := by
    change (run expandRestore clipped).mem = clipped.mem
    rw [show run expandRestore clipped = _ from returned]
    exact finalLink.2.2
  have digest (i : Fin 64) : out.mem.read (clampOutput out + BitVec.ofNat 64 i.val) =
      (hashSeed c.seed)[i.val].toBitVec := by
    unfold clampOutput
    rw [toDst, ← c.shaData.output]
    exact sha.digest i
  refine ⟨clamp, restore, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (run expandRestore clipped).regs.get .rsp = _
    rw [show run expandRestore clipped = _ from returned, finalLink.1, clippedSP, stack.1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · change (run expandRestore clipped).rip = _
    rw [show run expandRestore clipped = _ from returned, finalLink.2.1, clippedSP, stack.2.2, onLink]
  · intro i
    change (run expandRestore clipped).regs.get (savedReg i) = _
    rw [show run expandRestore clipped = _ from returned, restored_register, clippedSP, stack.2.1]
    have keep : clipped.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
      apply Mem.readN_congr
      intro j fit
      change j < 8 at fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have b : savedOffset i + j < 48 := by unfold savedOffset; have := i.isLt; omega
      exact c.savedByte sha ⟨_, b⟩ (saved ⟨_, b⟩)
    rw [show 8 * (5 - i.val) = savedOffset i from rfl, keep, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i
  · change (run expandRestore clipped).regs.get .rax = _
    rw [show run expandRestore clipped = _ from returned, restored_status]
    exact (congrArg (·.get .rax) control.1).trans sha.abi.status
  · change (run expandRestore clipped).ms = none
    rw [show run expandRestore clipped = _ from returned, restored_live]
    exact view.live
  · intro i
    rw [finalMem, rfc_agrees]
    have h := Crypto.Ed25519.PublicKey.X86_64.clamp_reference out sha.abi.live (hashSeed c.seed) digest i
    rw [clampOutput, toDst] at h
    exact h
  · intro i
    rw [finalMem, rfc_agrees, Vector.getElem_ofFn, getElem!_pos _ _ (by have := i.isLt; omega)]
    let j : Fin 64 := ⟨32 + i.val, by have := i.isLt; omega⟩
    let p := c.cpu.regs.get .rsi + BitVec.ofNat 64 j.val
    have differs (k : Fin 32) : p ≠ c.cpu.regs.get .rsi + BitVec.ofNat 64 k.val := by
      intro collision
      have same : BitVec.ofNat 64 j.val = BitVec.ofNat 64 k.val := (BitVec.add_right_inj _).mp collision
      have val := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val < 2^64),
         Nat.mod_eq_of_lt (by have := k.isLt; omega : k.val < 2^64), j] at val
      have := k.isLt
      omega
    have noFirst : p ≠ out.regs.get .rbx := by
      rw [toDst]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using differs ⟨0, by decide⟩
    have noLast : p ≠ out.regs.get .rbx + 31#64 := by rw [toDst]; exact differs ⟨31, by decide⟩
    have h := digest j
    rw [clampOutput, toDst] at h
    exact (clamp_keeps out sha.abi.live p noFirst noLast).trans h

end Crypto.Ed25519.Expand.X86_64
