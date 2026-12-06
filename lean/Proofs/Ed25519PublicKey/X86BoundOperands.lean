import Proofs.Ed25519PublicKey.X86NeutralPoint
import Proofs.Ed25519PublicKey.X86PublicKeySave
import Proofs.Ed25519PublicKey.X86ScheduledLocalResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (basePoint reference)
open Crypto.X86_64 (Environment platformState byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset)
open Crypto.ARM64.Imported (address_delta write64_cells_outside caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem access_live {decoder image base authority s code}
    (access : MachineSeedAccess decoder image base authority s code) (nonempty : code ≠ []) :
    s.ms = none := by
  cases access with
  | nil => exact (nonempty rfl).elim
  | next head _ => exact head.live

private theorem fieldAt_callPush (s : Cpu) (sp link : Val) (offset : Nat) (small : offset ≤ 160) :
    fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + BitVec.ofNat 64 offset) =
      fieldAt s (sp + 64#64 + BitVec.ofNat 64 offset) := by
  let dst := sp + 64#64 + BitVec.ofNat 64 offset
  let pushed := s.mem.writeSize .q (sp - 8#64) link
  have word (off : Nat) (fits : off ≤ 24) :
      pushed.readSize .q (dst + BitVec.ofNat 64 off) = s.mem.readSize .q (dst + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64, show byteView pushed = _ from byteView_write64 (m := s.mem) _ _]
    apply read64_eq_of_cells
    intro j
    apply write64_cells_outside
    have base : sp + 64#64 = sp - 8#64 + 72#64 := by
      rw [show 72#64 = 8#64 + 64#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    dsimp only [dst]
    rw [base, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  have zero : pushed.readSize .q dst = s.mem.readSize .q dst := by simpa using word 0 (by decide)
  have one : pushed.readSize .q (dst + 8) = s.mem.readSize .q (dst + 8) := word 8 (by decide)
  have two : pushed.readSize .q (dst + 16) = s.mem.readSize .q (dst + 16) := word 16 (by decide)
  have three : pushed.readSize .q (dst + 24) = s.mem.readSize .q (dst + 24) := word 24 (by decide)
  unfold fieldAt memoryWords
  change (Crypto.X25519.Add.Words.mk (pushed.readSize .q dst) (pushed.readSize .q (dst + 8))
    (pushed.readSize .q (dst + 16)) (pushed.readSize .q (dst + 24))).bytes = _
  rw [zero, one, two, three]

private theorem pointAt_callPush (s : Cpu) (sp link : Val) :
    pointAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64) = pointAt s (sp + 64#64) := by
  have x := fieldAt_callPush s sp link 0 (by decide)
  change fieldAt _ (sp + 64#64 + 0#64) = fieldAt _ (sp + 64#64 + 0#64) at x
  rw [BitVec.add_zero] at x
  have y : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 32) =
      fieldAt s (sp + 64#64 + 32) := fieldAt_callPush s sp link 32 (by decide)
  have z : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 64) =
      fieldAt s (sp + 64#64 + 64) := fieldAt_callPush s sp link 64 (by decide)
  have t : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 96) =
      fieldAt s (sp + 64#64 + 96) := fieldAt_callPush s sp link 96 (by decide)
  simp only [pointAt, x, y, z, t]


theorem linkedPointInput (entry parent : Cpu) (link addr : Val)
    (source : entry.regs.get .rsi = parent.regs.get .rsp + 64#64)
    (memory : entry.mem = parent.mem.writeSize .q (parent.regs.get .rsp - 8#64) link)
    (address : addr = parent.regs.get .rsp + 64#64) :
    encodingPoint entry = pointAt parent addr := by
  have memOnly (t u : Cpu) (p : Val) (same : t.mem = u.mem) : pointAt t p = pointAt u p := by
    unfold pointAt fieldAt memoryWords
    rw [same]
  change pointAt entry (entry.regs.get .rsi) = pointAt parent addr
  rw [source, address]
  exact (memOnly _ _ _ memory).trans (pointAt_callPush parent _ _)

attribute [local irreducible] publicSaved publicExpandEntry publicExpanded publicMultiplied publicEncoded
  publicEncodeEntry publicMultiplyEntry publicExpandReady publicEncodeReady publicMultiplyReady

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem publicKey_encodePointRead {windows base authority s}
    (path : PublicKeyPlacement windows base authority s)
    (mulStack : (publicMultiplied windows s).regs.get .rsp = (publicExpanded windows s).regs.get .rsp) :
    encodingPoint (publicEncodeEntry windows s) =
      pointAt (publicMultiplied windows s) ((publicMultiplyEntry windows s).regs.get .rdi) := by
  have multiplied := publicKeyMultiply_arguments path (access_live path.multiplyArgs (by decide))
  have encoded := publicKeyEncode_arguments path (access_live path.encodeArgs (by decide))
  exact linkedPointInput _ _ _ _ encoded.2.1 encoded.2.2.2
    (multiplied.1.trans (congrArg (· + 64#64) mulStack.symm))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem publicKey_encodeDestination {windows base authority s}
    (path : PublicKeyPlacement windows base authority s)
    (expandKeeps : (publicExpanded windows s).regs.get .rbx = (publicExpandEntry s).regs.get .rbx)
    (mulKeeps : (publicMultiplied windows s).regs.get .rbx = (publicMultiplyEntry windows s).regs.get .rbx) :
    (publicEncodeEntry windows s).regs.get .rdi = s.regs.get .rsi := by
  have live := access_live path.save (by decide)
  obtain ⟨savedLive, _, savedRegs, _⟩ := publicKeySaved_effect s live
  have expanded := publicKeyExpand_arguments path savedLive
  have multiplied := publicKeyMultiply_arguments path (access_live path.multiplyArgs (by decide))
  have encoded := publicKeyEncode_arguments path (access_live path.encodeArgs (by decide))
  have output : (publicSaved s).regs.get .rsi = s.regs.get .rsi := by
    rw [savedRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  exact encoded.1.trans (mulKeeps.trans (multiplied.2.2.2.1.trans
    (expandKeeps.trans (expanded.2.2.1.trans output))))

attribute [local irreducible] publicKeyReturned publicKeyReadyReturn mulPrefix

private theorem marked_live (encoded : Cpu) (running : encoded.ms = none) :
    (step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ encoded).ms = none := by
  rw [step_mov_reg_imm _ _ _ running]
  exact running

private theorem publicKey_readyLive (windows : Bool) (base : Val) (s : Cpu)
    (running : (publicEncoded windows base s).ms = none) :
    (publicKeyReadyReturn windows base s).ms = none := by
  unfold publicKeyReadyReturn
  exact marked_live _ running

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem publicKey_neutral {windows base authority s}
    (path : PublicKeyPlacement windows base authority s) (seed : Vector UInt8 32) :
    accumulator (mulEntered (publicMultiplyEntry windows s)) = prefixPoint basePoint (signingScalar seed) 256 0 :=
  mulEntered_initial _ _ _ (access_live path.multiply.neutral (by decide)) (access_live path.multiply.index (by decide))

private theorem marked_mem (encoded : Cpu) (running : encoded.ms = none) :
    (step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ encoded).mem = encoded.mem := by
  rw [step_mov_reg_imm _ _ _ running]

private theorem publicKey_readyMemory (windows : Bool) (base : Val) (s : Cpu)
    (running : (publicEncoded windows base s).ms = none) :
    (publicKeyReadyReturn windows base s).mem = (publicEncoded windows base s).mem := by
  unfold publicKeyReadyReturn
  exact marked_mem _ running

private theorem incomingReturn_contains {windows sp} (valid : (incomingReturn (x86Profile windows) sp).Valid)
    (j : Nat) (bound : j < 8) :
    (incomingReturn (x86Profile windows) sp).Contains (sp + BitVec.ofNat 64 j) := by
  cases windows <;> exact caller_region_contains_offset _ valid j bound

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem publicKey_keepsReturnAddress {windows base authority s} (path : PublicKeyPlacement windows base authority s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (scope : ScopedAuthority (publicKeyScope windows base s) authority) :
    (publicKeyReadyReturn windows base s).mem.readSize .q (s.regs.get .rsp) =
      s.mem.readSize .q (s.regs.get .rsp) := by
  have running := access_live path.restore (by decide)
  rw [publicKey_readyMemory windows base s running]
  obtain ⟨events, trace⟩ := (publicKey_replays path).linkedEncoded
  apply Mem.readN_congr
  intro j bound
  let p := s.regs.get .rsp + BitVec.ofNat 64 j
  have held : (publicKeyScope windows base s).shared p :=
    .inr (.inr (.inr (incomingReturn_contains geometry.returnValid j bound)))
  exact trace.frame p (fun e present writes =>
    geometry.separates p held ((trace.borrowed scope e present).2.1 p writes))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
structure PublicKeyOperandPlacement (windows : Bool) (base : Val) (authority : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  expand : ExpandData windows (publicExpandEntry s) seed
  mulData : ∀ i < 256, MulRoundData authority (mulPrefix (publicMultiplyEntry windows s) i) basePoint
  counter : ∀ i < 256, (mulAdded (mulPrefix (publicMultiplyEntry windows s) i)).regs.get .r12 =
    BitVec.ofNat 64 (255 - i)
  scalarMemory : ∀ i < 256, ∀ j : Fin 32,
    let loopState := mulAdded (mulPrefix (publicMultiplyEntry windows s) i)
    loopState.mem.read (loopState.regs.get .rbp + BitVec.ofNat 64 j.val) =
      (publicExpanded windows s).mem.read ((publicExpandEntry s).regs.get .rdi + BitVec.ofNat 64 j.val)
  mulReturn : MulReturnMath (publicMultiplyEntry windows s)
  encoder : EncodeReferencePlacement (base + 4672#64) (publicEncodeEntry windows s)
  expandKeeps : (publicExpanded windows s).regs.get .rbx = (publicExpandEntry s).regs.get .rbx
  mulKeeps : (publicMultiplied windows s).regs.get .rbx = (publicMultiplyEntry windows s).regs.get .rbx
  mulStack : (publicMultiplied windows s).regs.get .rsp = (publicExpanded windows s).regs.get .rsp
  readyStack : (publicKeyReadyReturn windows base s).regs.get .rsp = (publicSaved s).regs.get .rsp
  linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  preserved : ∀ i : Fin 6, let addr := savedBase s + BitVec.ofNat 64 (savedOffset i)
    (publicKeyReadyReturn windows base s).mem.readSize .q addr = (publicSaved s).mem.readSize .q addr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem publicKey_referencePlacement {windows base authority s seed}
    (path : PublicKeyPlacement windows base authority s)
    (data : PublicKeyOperandPlacement windows base authority s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) authority) :
    PublicKeyReferencePlacement windows base authority s seed := by
  have destination := publicKey_encodeDestination path data.expandKeeps data.mulKeeps
  have pointRead := publicKey_encodePointRead path data.mulStack
  have running := access_live path.restore (by decide)
  have saved := publicKeySavedFrame_of_preservation s (publicKeyReadyReturn windows base s)
    (access_live path.save (by decide)) (publicKey_readyLive windows base s running)
    data.readyStack (publicKey_keepsReturnAddress path geometry rights) data.linkCanonical data.preserved
  exact ⟨data.expand, publicKey_neutral path seed, data.mulData, data.counter, data.scalarMemory,
    data.mulReturn, data.encoder, pointRead, destination, running, saved⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledResultFromOperands {windows base authority s seed}
    (path : PublicKeyPlacement windows base authority s)
    (data : PublicKeyOperandPlacement windows base authority s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) authority)
    (env : Environment (publicKeyScope windows base s)) :
    ∃ events out, LinkedReplay windows base authority s events (publicKeyReturned windows base s) ∧
      LinkedSchedule windows base authority env 0 s events out ∧
      fieldAt out (s.regs.get .rsi) = reference seed ∧ PublicKeyABI s out ∧
      platformState out = platformState s ∧
      ∀ p, (publicKeyScope windows base s).shared p → out.mem.read p = s.mem.read p :=
  publicKey_scheduledLocalResult path (publicKey_referencePlacement path data geometry rights) geometry rights env

end Crypto.Ed25519.PublicKey.X86_64
