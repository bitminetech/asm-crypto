import Proofs.SHA512Final.X86Frame

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_word savedBase savedOffset
  restoredState restored_stack_and_link restored_status restored_live restored_register return_run)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state enteredCaller)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsOtherText)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedFinalPath pathKeepsByte RepairedFinalAccess
  zeroStatusReturnGrants statusView)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64 (savedReg)

def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure ReturnEntry (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop
    extends DigestEntry base authority s input where
  returnValid : (returnSlot s).Valid
  returnRead : ∀ p, (returnSlot s).Contains p → canonical p = true ∧ authority.readable p
  returnContext : (returnSlot s).Disjoint (context s)
  returnDigest : (returnSlot s).Disjoint (digest s)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackRead : ∀ p, (stack s).Contains p → canonical p = true ∧ authority.readable p

def done (s : Cpu) (input : Input) := run finalRestoreCode (emitted s input)

set_option maxHeartbeats 3500000 in
private theorem addressDelta (s : Cpu) (off : Nat) (fit : off < 56) :
    let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off
    696 ≤ (p - (s.regs.get .rsp - 760#64)).toNat ∧
      8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧ 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat := by
  have d (u k v : Val) : u - 48#64 + k - (u - v) = v - 48#64 + k := by bv_omega
  simp only [d, show (760#64 : Val) - 48#64 = 712#64 from rfl,
    show (56#64 : Val) - 48#64 = 8#64 from rfl, show (64#64 : Val) - 48#64 = 16#64 from rfl]
  rw [← show BitVec.ofNat 64 712 = 712#64 from rfl, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
    ← show BitVec.ofNat 64 16 = 16#64 from rfl]
  simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

private theorem returnByte {base a s input} (entry : ReturnEntry base a s input) (off : Nat) (fit : off < 56) :
    let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off
    (emitted s input).mem.read p = (finalSaved s).mem.read p := by
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off
  have delta := addressDelta s off fit
  have other : ¬(context s).Contains p ∧ ¬(digest s).Contains p := by
    by_cases seen : off < 48
    · have stk : (stack s).Contains p := by
        have identity (x k : Val) : x - 48#64 + k = x - 760#64 + 712#64 + k := by bv_omega
        change (stack s).Contains (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off)
        rw [identity, BitVec.add_assoc, ← show BitVec.ofNat 64 712 = 712#64 from rfl, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ entry.stackValid _ (by change 712 + off < 760; omega)
      exact ⟨fun hit => entry.stateStack p ⟨hit, stk⟩, fun hit => entry.digestStack p ⟨hit, stk⟩⟩
    · have visible : (returnSlot s).Contains p := by
        have offset : BitVec.ofNat 64 off = 48#64 + BitVec.ofNat 64 (off - 48) := by
          rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega : off = 48 + (off - 48))
        change (returnSlot s).Contains (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off)
        rw [offset, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        exact caller_region_contains_offset _ entry.returnValid _ (by change off - 48 < 8; omega)
      exact ⟨fun hit => entry.returnContext p ⟨visible, hit⟩, fun hit => entry.returnDigest p ⟨visible, hit⟩⟩
  let chain := regionSlice (context s) 0 64
  let buffer := regionSlice (context s) 72 128
  have chainFits : 0 + 64 ≤ (context s).bytes := by change 0 + 64 ≤ 200; decide
  have bufferFits : 72 + 128 ≤ (context s).bytes := by change 72 + 128 ≤ 200; decide
  have noChain : ¬chain.Contains p := fun h => other.1 (regionSlice_inside _ 0 64 entry.contextValid chainFits p h)
  have hash : 64 ≤ (p - s.regs.get .rdi).toNat := by
    have distance := caller_outside_delta chain (regionSlice_valid _ 0 64 entry.contextValid chainFits) p noChain
    change 64 ≤ (p - (s.regs.get .rdi + 0#64)).toNat at distance
    simpa only [BitVec.add_zero] using distance
  have noBuffer : ¬buffer.Contains p := fun h => other.1 (regionSlice_inside _ 72 128 entry.contextValid bufferFits p h)
  have pad : 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat :=
    caller_outside_delta buffer (regionSlice_valid _ 72 128 entry.contextValid bufferFits) p noBuffer
  exact emitted_keeps_frame entry.toDigestEntry p ⟨delta.1, delta.2.1, delta.2.2, hash, pad⟩ other.2

private theorem returnWord {base a s input} (entry : ReturnEntry base a s input) :
    (emitted s input).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := s.regs.get .rsp + BitVec.ofNat 64 j
  have address : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) = p := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 j = _
    rw [BitVec.sub_add_cancel]
  have keep := returnByte entry (48 + j) (by omega)
  change (emitted s input).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j)) =
    (finalSaved s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j)) at keep
  rw [address] at keep
  have away : 48 ≤ (p - savedBase s).toNat := by
    have reshape (x k : Val) : x + k - (x - 48#64) = 48#64 + k := by bv_omega
    change 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j - (s.regs.get .rsp - 48#64)).toNat
    rw [reshape, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2^64)]
    omega
  exact keep.trans (Crypto.SHA512Blocks.X86_64.Caller.savedRead s entry.live p away)

private theorem savedWord {base a s input} (entry : ReturnEntry base a s input) (i : Fin 6) :
    (emitted s input).mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      s.regs.get (savedReg i) := by
  have read : (finalSaved s).mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      s.regs.get (savedReg i) := by
    have reached : finalSaved s = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 entry.live
    rw [reached, (entered_caller_state s 8#64 4).2.2.2, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  refine Eq.trans ?_ read
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact returnByte entry _ (by have := i.isLt; omega)

structure RestoredAt (base : Val) (a : Authority) (s before : Cpu) : Prop where
  placement : RepairedFinalAccess base a before finalRestoreCode
  beforePC : before.rip = base + 255#64
  beforeSP : before.regs.get .rsp = s.regs.get .rsp - 56#64
  beforeLive : before.ms = none
  path : RepairedFinalPath base a before (run finalRestoreCode before)
  memory : (run finalRestoreCode before).mem = before.mem
  pc : (run finalRestoreCode before).rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : (run finalRestoreCode before).regs.get .rsp = s.regs.get .rsp + 8#64
  live : (run finalRestoreCode before).ms = none
  status : (run finalRestoreCode before).regs.get .rax = 0#64
  saved : ∀ i : Fin 6, (run finalRestoreCode before).regs.get (savedReg i) = s.regs.get (savedReg i)

abbrev Restored (base : Val) (a : Authority) (s : Cpu) (input : Input) :=
  RestoredAt base a s (emitted s input)

private structure RestoreABI (s e out : Cpu) : Prop where
  memory : out.mem = e.mem
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)

set_option maxRecDepth 8192 in
private theorem restoreABI {s e : Cpu} (alive : e.ms = none) (stack : e.regs.get .rsp = s.regs.get .rsp - 56#64)
    (link : e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp))
    (canon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (slots : ∀ i : Fin 6, e.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      s.regs.get (savedReg i)) : RestoreABI s e (run finalRestoreCode e) := by
  let status := step Crypto.SHA512Blocks.X86_64.Caller.zeroStatus e
  have effects := statusView e alive
  have statusLink : status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [show status.mem = _ from effects.2.2.1, show status.regs.get .rsp = _ from effects.2.1]
    exact link
  have statusCanon := (congrArg X86.canonical statusLink).trans canon
  have finish : run finalRestoreCode e = restoredState status 8#64 4 := by
    change run (Crypto.SHA512Blocks.X86_64.Caller.zeroStatus :: Crypto.HMACSHA256.X86_64.returnCode 8#64 4) e = _
    exact return_run status 8#64 4 effects.1 statusCanon
  have ret := restored_stack_and_link status 8#64 4
  refine ⟨(congrArg Cpu.mem finish).trans (ret.2.2.trans effects.2.2.1),
    (congrArg Cpu.rip finish).trans (ret.2.1.trans statusLink), ?_,
    (congrArg Cpu.ms finish).trans ((restored_live _ _ _).trans effects.1),
    (congrArg (fun t : Cpu => t.regs.get .rax) finish).trans ((restored_status _ _ _).trans effects.2.2.2), ?_⟩
  · rw [finish, ret.1, show status.regs.get .rsp = _ from effects.2.1, stack]
    bv_omega
  · intro i
    rw [finish, restored_register, show status.mem = _ from effects.2.2.1,
      show status.regs.get .rsp = _ from effects.2.1, stack,
      show s.regs.get .rsp - 56#64 + 8#64 = s.regs.get .rsp - 48#64 by bv_omega]
    exact slots i

set_option maxRecDepth 8192 in
private theorem restore_from_phase {base : Val} {a : Authority} {s e : Cpu} {input : Input} (entry : ReturnEntry base a s input)
    (pc : e.rip = base + 255#64) (stack : e.regs.get .rsp = s.regs.get .rsp - 56#64)
    (alive : e.ms = none) (code : loaded final base e)
    (link : e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp))
    (save : ∀ i : Fin 6, e.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      s.regs.get (savedReg i)) :
    RestoredAt base a s e := by
  have canonical := (congrArg X86.canonical link).trans entry.returnCanonical
  have read (j : Nat) (fit : j < 56) :
      X86.canonical (e.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
      a.readable (e.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) := by
    rw [stack, show s.regs.get .rsp - 56#64 + 8#64 = s.regs.get .rsp - 48#64 by bv_omega]
    by_cases own : j < 48
    · have address (p k : Val) : p - 48#64 + k = p - 760#64 + 712#64 + k := by bv_omega
      rw [address, BitVec.add_assoc, ← show BitVec.ofNat 64 712 = 712#64 from rfl, ← BitVec.ofNat_add]
      exact entry.stackRead _ (caller_region_contains_offset _ entry.stackValid _
        (by change 712 + j < 760; omega))
    · have tail : BitVec.ofNat 64 j = 48#64 + BitVec.ofNat 64 (j - 48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega : j = 48 + (j - 48))
      rw [tail, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      exact entry.returnRead _ (caller_region_contains_offset _ entry.returnValid _
        (by change j - 48 < 8; omega))
  have grants := zeroStatusReturnGrants e a 8#64 4 alive canonical read
  have place : RepairedFinalAccess base a e finalRestoreCode :=
    fragmentPlacement_fromText (off := 255) (by decide +kernel) pc code entry.code grants.1 grants.2
  have abi := restoreABI alive stack link entry.returnCanonical save
  exact ⟨place, pc, stack, alive, MachineSeedPath.fragment place, abi.memory, abi.pc, abi.stack, abi.live, abi.status, abi.saved⟩

set_option maxRecDepth 8192 in
private theorem emitted_stack_at {base a s back input} (entry : ReturnEntry base a s input)
    (prior : DigestReadyAt base a s back) :
    (run finalEmitCode back).regs.get .rsp = s.regs.get .rsp - 56#64 := by
  have apart (i j : Fin 8) :
      64 ≤ (digestAddress back i.val + BitVec.ofNat 64 j.val - back.regs.get .rbp).toNat := by
    rw [digestAddress, prior.state, prior.output, BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val + j.val)
    have chain : (context s).Contains p := caller_region_contains_offset _ entry.contextValid _
      (by change 8 * i.val + j.val < 200; have := i.isLt; have := j.isLt; omega)
    exact caller_outside_delta (digest s) entry.digestValid p (fun out => entry.digestContext p ⟨out, chain⟩)
  exact (finalEmit_effect back prior.live apart).stack.trans prior.stack

private theorem emitted_pc_at {base a s back} (prior : DigestReadyAt base a s back) :
    (run finalEmitCode back).rip = base + 255#64 := by
  rw [finalEmit_pc back prior.live, prior.pc, BitVec.add_assoc]
  rfl

private theorem restore_link_at (s e : Cpu)
    (stack : e.regs.get .rsp = s.regs.get .rsp - 56#64)
    (loaded : e.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [stack, BitVec.add_assoc, show (8#64 + 48#64 : Val) = 56#64 from rfl, BitVec.sub_add_cancel]
  exact loaded

set_option maxRecDepth 8192 in
theorem restore_final {base a s input} (entry : ReturnEntry base a s input) : Restored base a s input :=
  @restore_from_phase base a s (emitted s input) input entry
    (emitted_pc_at (digest_ready entry.toDigestEntry))
    (emitted_stack_at entry (digest_ready entry.toDigestEntry))
    (finalEmit_live (digestSite s input) (digest_ready entry.toDigestEntry).live)
    (fragment_keepsOtherText (digest_ready entry.toDigestEntry).emission entry.code
      (digest_ready entry.toDigestEntry).loaded)
    (restore_link_at s (emitted s input) (emitted_stack_at entry (digest_ready entry.toDigestEntry))
      (returnWord entry))
    (savedWord entry)

end Crypto.SHA512Final.X86_64
