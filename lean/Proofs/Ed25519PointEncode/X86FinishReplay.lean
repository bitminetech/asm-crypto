import Proofs.Ed25519PointEncode.X86FinishValue

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess seedDecode)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)

private abbrev permitted (auth : Authority) (a : DataAccess) :=
  ∀ p, DataByte a p → canonical p = true ∧ (if a.write then auth.writable p else auth.readable p)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem copyGrants (s : Cpu) (auth : Authority) (i : Nat) (live : s.ms = none)
    (read : permitted auth ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i), 8⟩)
    (write : permitted auth ⟨true, s.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩)
    {tail : List Instr}
    (next : observedDataGrants auth tail (copyOnly s i)) :
    observedDataGrants auth (copyWordCode i ++ tail) s := by
  refine ⟨⟨[⟨false, s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i), 8⟩], ?_, ?_⟩,
    ⟨⟨[⟨true, s.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩], ?_, ?_⟩, next⟩⟩
  · simp [loadLocal, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  · simpa only [List.mem_singleton, forall_eq] using read
  · rw [loadLocalEffect _ _ _ live]
    simp [storeOutput, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get_set_ne]
  · simpa only [List.mem_singleton, forall_eq] using write

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem signGrants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (rx : permitted auth ⟨false, s.regs.get .rsp, 8⟩)
    (ry : permitted auth ⟨false, s.regs.get .rsp + 56#64, 8⟩)
    (wy : permitted auth ⟨true, s.regs.get .rbx + 24#64, 8⟩)
    {tail : List Instr} (next : observedDataGrants auth tail (signStored s)) :
    observedDataGrants auth (signCode ++ tail) s := by
  let x := step loadSign s
  let shifted := step cutSign x
  let y := step (loadLocal .rdx 56) shifted
  let merged := step mergeSign y
  have a := loadSignEffect s live
  have b := cutSignEffect x ((congrArg Cpu.ms a).trans live)
  have c := loadLocalEffect shifted .rdx 56 (congrArg (fun v => v.2.2.2) b)
  have d := mergeSignEffect y ((congrArg Cpu.ms c).trans (congrArg (fun v => v.2.2.2) b))
  have shiftedRegs : shifted.regs = _ := congrArg Prod.fst b
  have mergedRegs : merged.regs = _ := congrArg Prod.fst d
  have shiftedStack : shifted.regs.get .rsp = s.regs.get .rsp := by
    rw [shiftedRegs, show x = _ from a]
    simp [Regs.get_set_ne]
  have mergedOutput : merged.regs.get .rbx = s.regs.get .rbx := by
    rw [mergedRegs, show y = _ from c, shiftedRegs, show x = _ from a]
    simp [Regs.get_set_ne]
  refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[⟨false, s.regs.get .rsp + 56#64, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[⟨true, s.regs.get .rbx + 24#64, 8⟩], ?_, ?_⟩, next⟩⟩⟩⟩⟩
  · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  · simpa only [List.mem_singleton, forall_eq] using rx
  · change Crypto.BlsFpNeg.X86_64.localAccesses shifted (loadLocal .rdx 56) = _
    simp [loadLocal, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, shiftedStack]
  · simpa only [List.mem_singleton, forall_eq] using ry
  · change Crypto.BlsFpNeg.X86_64.localAccesses merged (storeOutput .rdx 24) = _
    simp [storeOutput, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, mergedOutput]
  · simpa only [List.mem_singleton, forall_eq] using wy

private theorem readPermitted {base : Val} {c : Invocation base} {s : Cpu} (tail : FinishTail c s)
    (i : Nat) (fit : i + 8 ≤ 64) :
    permitted c.auth ⟨false, s.regs.get .rsp + BitVec.ofNat 64 i, 8⟩ := by
  rintro p ⟨j, small, rfl⟩
  change j < 8 at small
  rw [tail.stack]
  have address : c.cpu.regs.get .rsp - 152#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 j =
      (stackRegion c.cpu).base + BitVec.ofNat 64 (240 + i + j) := by
    unfold stackRegion
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  change canonical (_ + BitVec.ofNat 64 j) = true ∧ c.auth.readable (_ + BitVec.ofNat 64 j)
  rw [address]
  have within := caller_region_contains_offset _ c.stackValid (240 + i + j) (by change 240 + i + j < 392; omega)
  exact ⟨c.addresses _ (.inr (.inl within)), c.stackRead _ within⟩

private theorem writePermitted {base : Val} {c : Invocation base} {s : Cpu} (tail : FinishTail c s)
    (i : Nat) (fit : i + 8 ≤ 32) :
    permitted c.auth ⟨true, s.regs.get .rbx + BitVec.ofNat 64 i, 8⟩ := by
  rintro p ⟨j, small, rfl⟩
  change j < 8 at small
  change canonical (s.regs.get .rbx + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = true ∧
    c.auth.writable (s.regs.get .rbx + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
  rw [tail.destination, BitVec.add_assoc, ← BitVec.ofNat_add]
  have within := caller_region_contains_offset _ c.outputFits (i + j) (by change i + j < 32; omega)
  exact ⟨c.addresses _ (.inr (.inr within)), c.outputWrite _ within⟩

theorem FinishTail.grants {base : Val} {c : Invocation base} {s : Cpu} (tail : FinishTail c s) :
    observedDataGrants c.auth encodeFinishCode s := by
  have sign := signStoredEffect s tail.live
  let signed := signStored s
  let first := copyOnly signed 0
  let second := copyOnly first 1
  have a := copyEffect signed 0 sign.live
  have b := copyEffect first 1 a.live
  have read (u : Cpu) (stack : u.regs.get .rsp = s.regs.get .rsp) (i : Nat) (fit : i + 8 ≤ 64) :
      permitted c.auth ⟨false, u.regs.get .rsp + BitVec.ofNat 64 i, 8⟩ := by
    rw [stack]
    exact readPermitted tail i fit
  have write (u : Cpu) (target : u.regs.get .rbx = s.regs.get .rbx) (i : Nat) (fit : i + 8 ≤ 32) :
      permitted c.auth ⟨true, u.regs.get .rbx + BitVec.ofNat 64 i, 8⟩ := by
    rw [target]
    exact writePermitted tail i fit
  have last := copyGrants second c.auth 2 b.live
    (read second (b.stack.trans (a.stack.trans sign.stack)) 48 (by decide))
    (write second (b.target.trans (a.target.trans sign.target)) 16 (by decide))
    (tail := []) trivial
  have middle := copyGrants first c.auth 1 a.live
    (read first (a.stack.trans sign.stack) 40 (by decide))
    (write first (a.target.trans sign.target) 8 (by decide)) last
  have beginning := copyGrants signed c.auth 0 sign.live
    (read signed sign.stack 32 (by decide)) (write signed sign.target 0 (by decide)) middle
  exact signGrants s c.auth tail.live
    (by simpa only [BitVec.add_zero] using readPermitted tail 0 (by decide))
    (readPermitted tail 56 (by decide)) (writePermitted tail 24 (by decide)) beginning

theorem FinishTail.path {base : Val} {c : Invocation base} {s : Cpu} (tail : FinishTail c s) :
    MachineSeedAccess seedDecode encodeImage base c.auth s encodeFinishCode :=
  fragmentPlacement_fromText (by decide +kernel) tail.pc tail.code c.encodingCode tail.grants
    (finishState s tail.live).2.2.2.2

end Crypto.Ed25519.PointEncode.X86_64
