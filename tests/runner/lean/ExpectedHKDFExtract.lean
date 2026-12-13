import Proofs.HKDFSHA256.ExtractAllEqual

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

example (salt ikm : ByteList) (capacity : Nat) :
    (capacity < 96 + ikm.bytes.size → (hkdfExtract salt ikm capacity).status = 1) ∧
    (96 + ikm.bytes.size ≤ capacity →
      hkdfExtract salt ikm capacity =
        .ok (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes)
          (hmacInner ikm (hmacKey salt) capacity) ∧ (hkdfExtract salt ikm capacity).status = 0) ∧
    EthLib.Base.packBytes (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes) =
      EthLib.Cryptography.Hash.Hkdf.extract salt.bytes ikm.bytes := by
  obtain ⟨short, full⟩ := hmacSha256_entry_reference salt ikm capacity
  exact ⟨fun h => (short h).2, full, hkdfExtract_ethlib salt ikm⟩

namespace Crypto.HKDFSHA256.ARM64.hkdf_extract_profile

open Crypto.ARM64.Imported Crypto.HMACSHA256.ARM64
open Crypto.ARM64.CallFrame (State)

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HKDFExtract.arm64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HKDFExtract.arm64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.input.bytes.size) (j : Fin c.message.bytes.size) :
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0) = BitVec.ofNat 64 c.input.size ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0 + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0 + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.cpu.mem.read8 (c.state.cpu.readReg64 .x0 + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x1) = BitVec.ofNat 64 c.message.size ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x1 + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x1 + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    c.state.cpu.mem.read8 (c.state.cpu.readReg64 .x1 + BitVec.ofNat 64 (c.message.offset + j.val)) = c.message.bytes[j.val]!.toBitVec ∧
    c.input.size ≤ c.keyExtent ∧ c.message.size ≤ c.messageExtent ∧
    c.input.bytes.size < 2^61 ∧ c.message.bytes.size < 2^61 - 64 ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x2) = BitVec.ofNat 64 c.capacity := by
  let s := c.state.cpu
  let entered := extractCallee base s
  have available : 16 ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_left 16 _) c.caller.stackAvailable
  have valid : (extractFrame s).Valid := stackRegion_valid _ _ available
  have source : entered.readReg64 .x0 = s.readReg64 .x0 := extractCallee_reg base s 0 (by decide) (by decide)
  have data : entered.readReg64 .x1 = s.readReg64 .x1 := extractCallee_reg base s 1 (by decide) (by decide)
  have scratch : entered.readReg64 .x2 = s.readReg64 .x2 := extractCallee_reg base s 2 (by decide) (by decide)
  have equal p (off : ¬ (extractFrame s).Contains p) : s.mem.cells p = entered.mem.cells p :=
    (extractSaved_frame valid off).symm
  have key := c.caller.callee.keyEncoded.preserved c.caller.callee.keyLayout c.caller.callee.keyFits
    c.caller.callee.keyValid (fun p h => equal p (fun off => c.caller.saltAway p ⟨off, h⟩))
  have message := c.caller.callee.messageEncoded.preserved c.caller.callee.messageLayout c.caller.callee.messageFits
    c.caller.callee.messageValid (fun p h => equal p (fun off => c.caller.ikmAway p ⟨off, h⟩))
  rw [source] at key
  rw [data] at message
  have capacity : s.mem.read64 (entered.readReg64 .x2) = BitVec.ofNat 64 c.capacity := by
    rw [← c.caller.callee.capacityAt]
    apply read64_eq_of_cells
    intro i
    have fits : i.val < c.capacity := i.isLt.trans_le c.caller.callee.capacityMin
    exact equal _ (fun off => c.caller.scratchAway _ ⟨off,
      caller_region_contains_offset (entryScratch entered c.capacity) c.caller.callee.scratchValid i.val fits⟩)
  rw [scratch] at capacity
  exact ⟨key.size, key.offset, key.count, key.bytes i, message.size, message.offset, message.count,
    message.bytes j, c.caller.callee.keyFits, c.caller.callee.messageFits, c.caller.callee.keyLength, c.caller.callee.messageLength, capacity⟩

example {fast os base} (c : Invocation fast os base) :
    ((if fast then 528 else 816) ≤ c.state.cpu.sp.toNat) ∧
    (c.state.cpu.readReg64 .x0).toNat % 8 = 0 ∧ (c.state.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    (c.state.cpu.readReg64 .x2).toNat % 8 = 0 ∧ (c.state.cpu.readReg64 .x3).toNat % 8 = 0 := by
  let s := c.state.cpu
  let entered := extractCallee base s
  have key : entered.readReg64 .x0 = s.readReg64 .x0 := extractCallee_reg base s 0 (by decide) (by decide)
  have data : entered.readReg64 .x1 = s.readReg64 .x1 := extractCallee_reg base s 1 (by decide) (by decide)
  have scratch : entered.readReg64 .x2 = s.readReg64 .x2 := extractCallee_reg base s 2 (by decide) (by decide)
  have output : entered.readReg64 .x3 = s.readReg64 .x3 := extractCallee_reg base s 3 (by decide) (by decide)
  refine ⟨?_, key ▸ c.caller.callee.keyAligned, data ▸ c.caller.callee.messageAligned,
    scratch ▸ c.caller.callee.scratchAligned, output ▸ c.caller.callee.macAligned⟩
  cases fast <;> exact c.caller.stackAvailable

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base)
    (same : SamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧
      c.Result a ∧ d.Result b ∧ a.cpu.pc = b.cpu.pc :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = instructionBudget c :=
  (equal fast os).instructionTiming.2 c

example {fast os base} (c : Invocation fast os base) : 5 ≤ instructionBudget c :=
  Nat.le_add_right 5 _

example (fast : Bool) (os : System) {base} (c : Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧
      trace.getLast? = some ⟨routineAddress base extract + 16#64, c.state.cpu.readReg64 .lr,
        c.state.cpu.sp, c.state.cpu.sp, []⟩ ∧ out.cpu.sp = c.state.cpu.sp ∧ out.cpu.pc = c.state.cpu.readReg64 .lr ∧
      out.fpcr = c.state.fpcr ∧ FinishPlatform c.state.cpu out.cpu ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = c.state.cpu.readReg64 (savedRegister i.val)) ∧
      (c.capacity < 96 + c.message.bytes.size → out.cpu.readReg64 .x0 = 1#64 ∧
        ∀ p, c.Scope.protected p → ¬ (extractFrame c.state.cpu).Contains p → ¬ (entrySaved (extractCallee base c.state.cpu)).Contains p →
          out.cpu.mem.cells p = c.state.cpu.mem.cells p) ∧
      (96 + c.message.bytes.size ≤ c.capacity → out.cpu.readReg64 .x0 = 0#64 ∧
        memoryBytes32 out.cpu.mem (c.state.cpu.readReg64 .x3) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec ∧
        EthLib.Base.packBytes (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes) =
          EthLib.Cryptography.Hash.Hkdf.extract c.input.bytes c.message.bytes ∧
        EncodedByteList out.cpu.mem (c.state.cpu.readReg64 .x2 + 8#64)
          (hmacInner c.message (hmacKey c.input) c.capacity)) ∧
      (∀ p, c.Scope.protected p → ¬ (extractFrame c.state.cpu).Contains p →
        ¬ (profileEntryFrame fast (extractCallee base c.state.cpu)).Contains p →
        ¬ (⟨c.state.cpu.readReg64 .x2 + 8#64, 88 + c.message.bytes.size⟩ : Region).Contains p →
        ¬ (entryMac c.state.cpu).Contains p → out.cpu.mem.cells p = c.state.cpu.mem.cells p) ∧
      c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (equal fast os).concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.input c.message c.capacity
  refine ⟨out, trace, run, run.2.2, result.1.sp, result.1.link, result.2, result.1.platform, result.1.saved, ?_, ?_, result.1.frame, result⟩
  · intro h
    exact ⟨by rw [result.1.status, hkdfExtract, (small h).2], result.1.smallFrame h⟩
  · intro h
    exact ⟨by rw [result.1.status, hkdfExtract, (full h).2], result.1.prk h, hkdfExtract_ethlib _ _, result.1.scratch h⟩

end Crypto.HKDFSHA256.ARM64.hkdf_extract_profile

namespace Crypto.HKDFSHA256.X86_64.hkdf_extract_profile

open X86 Crypto.X86_64 Crypto.ARM64.Imported Crypto.HMACSHA256.X86_64

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HKDFExtract.x86_64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HKDFExtract.x86_64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.salt.bytes.size) (j : Fin c.ikm.bytes.size) :
    (byteView c.state.mem).read64 (c.state.regs.get .rdi) = BitVec.ofNat 64 c.salt.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 8#64) = BitVec.ofNat 64 c.salt.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 16#64) = BitVec.ofNat 64 c.salt.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rdi) + BitVec.ofNat 64 (c.salt.offset + i.val)) = c.salt.bytes[i.val]!.toBitVec ∧
    (byteView c.state.mem).read64 (c.state.regs.get .rsi) = BitVec.ofNat 64 c.ikm.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rsi) + 8#64) = BitVec.ofNat 64 c.ikm.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rsi) + 16#64) = BitVec.ofNat 64 c.ikm.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rsi) + BitVec.ofNat 64 (c.ikm.offset + j.val)) = c.ikm.bytes[j.val]!.toBitVec ∧
    c.salt.size ≤ c.saltExtent ∧ c.ikm.size ≤ c.ikmExtent ∧
    c.salt.bytes.size < 2^61 ∧ c.ikm.bytes.size < 2^61 - 64 ∧
    c.state.mem.readSize .q (c.state.regs.get .rdx) = BitVec.ofNat 64 c.capacity := by
  let s := c.state
  let entered := extractCallee base s
  have available : 16 ≤ (s.regs.get .rsp).toNat := Nat.le_trans (Nat.le_add_left 16 _) c.caller.stackAvailable
  have valid : (extractFrame s).Valid := stackRegion_valid _ _ available
  have eq p (off : ¬ (extractFrame s).Contains p) : (byteView s.mem).cells p = (byteView entered.mem).cells p := by
    simp only [byteView, Arm64.Memory.ofFn]
    have delta : 8 ≤ (p - (s.regs.get .rsp - 16#64)).toNat :=
      (by decide : 8 ≤ 16).trans (caller_outside_delta (extractFrame s) valid p off)
    rw [extractCallee_mem base s c.caller.live, store64_outside _ _ _ _ delta]
  have key := c.caller.callee.encodedKey.preserved c.caller.callee.keyLayout c.caller.callee.keyFits
    c.caller.callee.keyValid (fun p h => eq p (fun off => c.caller.saltAway p ⟨off, h⟩))
  have message := c.caller.callee.encodedMessage.preserved c.caller.callee.messageLayout c.caller.callee.messageFits
    c.caller.callee.messageValid (fun p h => eq p (fun off => c.caller.ikmAway p ⟨off, h⟩))
  have source : entered.regs.get .rdi = s.regs.get .rdi := extractCallee_reg base s _ (by decide) c.caller.live
  have data : entered.regs.get .rsi = s.regs.get .rsi := extractCallee_reg base s _ (by decide) c.caller.live
  have scratch : entered.regs.get .rdx = s.regs.get .rdx := extractCallee_reg base s _ (by decide) c.caller.live
  rw [source] at key
  rw [data] at message
  have capacity : s.mem.readSize .q (entered.regs.get .rdx) = BitVec.ofNat 64 c.capacity := by
    rw [← c.caller.callee.capacityAt, byteView_read64, byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have fits : i.val < c.capacity := i.isLt.trans_le c.caller.callee.capacityMin
    exact eq _ (fun off => c.caller.scratchAway _ ⟨off,
      caller_region_contains_offset (entryScratch entered c.capacity) c.caller.callee.scratchValid i.val fits⟩)
  rw [scratch] at capacity
  exact ⟨key.size, key.offset, key.count, key.bytes i, message.size, message.offset, message.count,
    message.bytes j, c.caller.callee.keyFits, c.caller.callee.messageFits, c.caller.callee.keyLength, c.caller.callee.messageLength, capacity⟩

example {fast os base} (c : Invocation fast os base) :
    ((if fast then 472 else 840) ≤ (c.state.regs.get .rsp).toNat) ∧
    (c.state.regs.get .rdi).toNat % 8 = 0 ∧ (c.state.regs.get .rsi).toNat % 8 = 0 ∧
    (c.state.regs.get .rdx).toNat % 8 = 0 ∧ (c.state.regs.get .rcx).toNat % 8 = 0 := by
  let s := c.state
  let entered := extractCallee base s
  have key : entered.regs.get .rdi = s.regs.get .rdi := extractCallee_reg base s _ (by decide) c.caller.live
  have data : entered.regs.get .rsi = s.regs.get .rsi := extractCallee_reg base s _ (by decide) c.caller.live
  have scratch : entered.regs.get .rdx = s.regs.get .rdx := extractCallee_reg base s _ (by decide) c.caller.live
  have output : entered.regs.get .rcx = s.regs.get .rcx := extractCallee_reg base s _ (by decide) c.caller.live
  refine ⟨?_, key ▸ c.caller.callee.keyAligned, data ▸ c.caller.callee.messageAligned,
    scratch ▸ c.caller.callee.scratchAligned, output ▸ c.caller.callee.macAligned⟩
  cases fast <;> exact c.caller.stackAvailable

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base)
    (same : SamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧
      c.Result a ∧ d.Result b ∧ a.rip = b.rip :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ steps : Nat, steps = 4 + entryInstructionCount fast os base (extractCallee base c.state) c.salt c.ikm c.capacity ∧
      ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (equal fast os).instructionTiming.2 c

example (fast : Bool) (os : System) {base} (c : Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ trace.getLast? = c.tail.getLast? ∧ out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧ out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧
      FinishSHAPlatform out = FinishSHAPlatform c.state ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.state.regs.get (savedReg i)) ∧
      (c.capacity < 96 + c.ikm.bytes.size → out.regs.get .rax = 1#64 ∧
        ∀ p, c.Scope.protected p → ¬ (extractFrame c.state).Contains p → ¬ (entrySaved (extractCallee base c.state)).Contains p →
          out.mem.read p = c.state.mem.read p) ∧
      (96 + c.ikm.bytes.size ≤ c.capacity → out.regs.get .rax = 0#64 ∧
        memoryBytes32 (byteView out.mem) (c.state.regs.get .rcx) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.salt.bytes c.ikm.bytes).map UInt8.toBitVec ∧
        EthLib.Base.packBytes (EthLib.Cryptography.Hash.Hmac.hmac32 c.salt.bytes c.ikm.bytes) =
          EthLib.Cryptography.Hash.Hkdf.extract c.salt.bytes c.ikm.bytes ∧
        EncodedByteList (byteView out.mem) (c.state.regs.get .rdx + 8#64)
          (hmacInner c.ikm (hmacKey c.salt) c.capacity)) ∧
      (∀ p, c.Scope.protected p → ¬ (extractFrame c.state).Contains p →
        ¬ (profileEntryWorkspace fast (extractCallee base c.state)).Contains p →
        ¬ (⟨c.state.regs.get .rdx + 8#64, 88 + c.ikm.bytes.size⟩ : Region).Contains p →
        ¬ (entryMac c.state).Contains p → out.mem.read p = c.state.mem.read p) ∧
      c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (equal fast os).concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.salt c.ikm c.capacity
  refine ⟨out, trace, run, run.choose_spec.2.2.2.1, result.stack, result.link, result.platform, result.saved, ?_, ?_, result.frame, result⟩
  · intro h
    exact ⟨by rw [result.status, hkdfExtract, (small h).2], result.smallFrame h⟩
  · intro h
    exact ⟨by rw [result.status, hkdfExtract, (full h).2], result.prk h, hkdfExtract_ethlib _ _, result.scratch h⟩

end Crypto.HKDFSHA256.X86_64.hkdf_extract_profile
