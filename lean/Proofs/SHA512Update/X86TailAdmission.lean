import Proofs.SHA512Update.X86TailLoop

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller
  (RepairedUpdateAccess TailCopyInput TailCopyView TailCopyPlacement UpdateTailPlacement tailCopyStart tailCopied
    tailCopyPrefix_effect zeroStatusReturnGrants)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)

structure TailSite (base : Val) (entry t : Cpu) (message : ByteList) (offset n : Nat) : Prop where
  cursor : t.rip = base + 178#64
  live : t.ms = none
  text : loaded update base t
  stack : t.regs.get .rsp = entry.regs.get .rsp - 56#64
  context : t.regs.get .rbx = entry.regs.get .rdi
  source : t.regs.get .rbp = entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + offset)
  readFits : offset + n ≤ message.bytes.size
  small : n < 128
  count : t.regs.get .r12 &&& 127#64 = BitVec.ofNat 64 n
  ret : t.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp)
  saved : ∀ i : Fin 6, t.mem.readSize .q (savedBase entry + BitVec.ofNat 64 (8 * (5 - i.val))) =
    entry.regs.get (savedReg i)

theorem return_admission {base rights message extent} {entry t done : Cpu}
    (caller : CallerMemory base rights entry message extent)
    (pc : done.rip = base + 211#64) (text : loaded update base done) (live : done.ms = none)
    (stack : done.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (preserved : ∀ p, ¬ (contextRegion entry).Contains p → done.mem.read p = t.mem.read p)
    (ret : t.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp))
    (saved : ∀ i : Fin 6, t.mem.readSize .q (savedBase entry + BitVec.ofNat 64 (8 * (5 - i.val))) =
      entry.regs.get (savedReg i)) :
    ReturnPlacement base rights entry done := by
  have popBase : done.regs.get .rsp + 8#64 = savedBase entry := by
    rw [stack]
    change _ = entry.regs.get .rsp - 48#64
    bv_omega
  have ra : done.regs.get .rsp + 8#64 + 48#64 = entry.regs.get .rsp := by
    rw [popBase, savedBase, BitVec.sub_add_cancel]
  have link : done.mem.readSize .q (done.regs.get .rsp + 8#64 + 48#64) = entry.mem.readSize .q (entry.regs.get .rsp) := by
    rw [ra, ← ret]
    apply read_qword
    intro j
    apply preserved
    intro h
    exact caller.contextLink _ ⟨h,
      caller_region_contains_offset _ caller.linkValid j.val j.isLt⟩
  have sf : 720 + 48 ≤ (frameRegion entry).bytes := by change 768 ≤ 768; decide
  have saveValid : (saveRegion entry).Valid := save_slice entry ▸ regionSlice_valid _ _ _ caller.frameValid sf
  have inFrame (j : Nat) (small : j < 48) :
      (frameRegion entry).Contains (savedBase entry + BitVec.ofNat 64 j) :=
    regionSlice_inside _ _ _ caller.frameValid sf _ (save_slice entry ▸ caller_region_contains_offset _ saveValid j small)
  have registers (i : Fin 6) :
      done.mem.readSize .q (done.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
        entry.regs.get (savedReg i) := by
    rw [popBase, ← saved i]
    apply read_qword
    intro j
    apply preserved
    intro h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact caller.contextFrame _ ⟨h, inFrame _ (by have := i.isLt; have := j.isLt; omega)⟩
  have read (j : Nat) (bound : j < 56) :
      canonical (done.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (done.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) := by
    rw [popBase]
    by_cases small : j < 48
    · have h := inFrame j small
      exact ⟨caller.canonicalRegion _ (.inr (.inr h)), caller.frameRead _ h⟩
    · have add : j = 48 + (j - 48) := by omega
      have eq : savedBase entry + BitVec.ofNat 64 j = entry.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
        conv => lhs; arg 2; rw [add]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
      rw [eq]
      have h := caller_region_contains_offset _ caller.linkValid (j - 48) (by change j - 48 < 8; omega)
      exact ⟨caller.canonicalRegion _ (.inl (.inr (.inl h))), caller.linkRead _ h⟩
  have canonicalLink : canonical (done.mem.readSize .q (done.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link]
    exact caller.returnCanonical
  have restore := zeroStatusReturnGrants done rights 8#64 4 live canonicalLink read
  have placed : RepairedUpdateAccess base rights done updateRestoreCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 211 updateRestoreCode = true by decide +kernel)
      pc text caller.image_authority restore.1 restore.2
  exact ⟨placed, link, caller.returnCanonical, stack, registers⟩

private theorem copy_args_memory (s : Cpu) (live : s.ms = none) : (tailCopyStart s).mem = s.mem := by
  unfold tailCopyStart
  simp (config := {decide := true}) [updateCopyArgsCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Value.writeView, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem CallerMemory.descriptor_byte {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (i : Nat) (within : i < message.bytes.size) :
    (descriptorRegion s extent).Contains (s.regs.get .rsi + BitVec.ofNat 64 (message.offset + i)) := by
  apply caller_region_contains_offset _ caller.descriptorValid
  change message.offset + i < extent
  have := caller.layout.2.2.2
  have := caller.messageFits
  omega

attribute [local irreducible] seedCopyPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tail_admission {base rights entry t message extent offset n}
    (caller : CallerMemory base rights entry message extent) (g : TailSite base entry t message offset n) :
    UpdateTailPlacement base rights t n ∧ TailCopyInput (tailCopyStart t) n ∧
      ReturnPlacement base rights entry (tailCopied t n) := by
  let s := tailCopyStart t
  let done := tailCopied t n
  let dst := regionSlice (contextRegion entry) 72 n
  have shape := updateCopyArgs_effect t g.live
  have pc : s.rip = base + 189#64 := by
    rw [show s.rip = _ from shape.pc, g.cursor, BitVec.add_assoc]
    rfl
  have target : s.regs.get .rdi = dst.base := by
    rw [show s.regs.get .rdi = _ from shape.dest, g.context]
    rfl
  have source : s.regs.get .rbp = entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + offset) :=
    shape.source.trans g.source
  have fits : 72 + n ≤ (contextRegion entry).bytes := by change 72 + n ≤ 200; have := g.small; omega
  have valid := regionSlice_valid _ _ _ caller.contextValid fits
  have inside (i : Nat) (bound : i < n) :
      (descriptorRegion entry extent).Contains (s.regs.get .rbp + BitVec.ofNat 64 i) := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact caller.descriptor_byte _ (by have := g.readFits; omega)
  have input : TailCopyInput s n := by
    refine ⟨g.small, shape.live, shape.count.trans g.count, ?_, ?_, ?_⟩
    · rw [pc]; exact caller.canonicalCode 189 (by decide)
    · rw [pc, BitVec.add_assoc]; exact caller.canonicalCode 211 (by decide)
    · intro i
      rw [target]
      apply caller_outside_delta dst valid
      intro h
      exact caller.contextDescriptor _ ⟨regionSlice_inside _ _ _ caller.contextValid fits _ h, inside i.val i.isLt⟩
  have args : RepairedUpdateAccess base rights t updateCopyArgsCode := by
    have noData : observedDataGrants rights updateCopyArgsCode t := by
      exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    exact fragmentPlacement_fromText (show checkedFragment seedDecode update 178 updateCopyArgsCode = true by decide +kernel)
      g.cursor g.text caller.image_authority noData shape.live
  have srcByte (j : Nat) (h : j < n) :
      canonical (s.regs.get .rbp + BitVec.ofNat 64 j) = true ∧ rights.readable (s.regs.get .rbp + BitVec.ofNat 64 j) :=
    ⟨caller.canonicalRegion _ (.inl (.inl (inside j h))), caller.descriptorRead _ (inside j h)⟩
  have dstByte (j : Nat) (h : j < n) :
      canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ rights.writable (s.regs.get .rdi + BitVec.ofNat 64 j) := by
    rw [target]
    have b := regionSlice_inside _ _ _ caller.contextValid fits _ (caller_region_contains_offset _ valid j h)
    exact ⟨caller.canonicalRegion _ (.inr (.inl b)), caller.contextWrite _ b⟩
  have loop := tail_loop_from_site input args g.text caller.image_authority pc srcByte dstByte
  have copy := tailCopyPrefix_effect s input n (Nat.le_refl n)
  have tested := copyTest_effect (seedCopyPrefix s n) copy.live (by rw [copy.pc]; exact input.exit)
  have stack : done.regs.get .rsp = entry.regs.get .rsp - 56#64 :=
    (congrArg (·.get .rsp) tested.registers).trans (copy.stack.trans (shape.stack.trans g.stack))
  have preserved (p : Val) (outside : ¬ (contextRegion entry).Contains p) : done.mem.read p = t.mem.read p := by
    have gap := caller_outside_delta _ valid p
      (fun h => outside (regionSlice_inside _ _ _ caller.contextValid fits p h))
    exact (congrArg (fun m : Mem => m.read p) tested.memory).trans
      ((copy.preserved p (by rw [target]; exact gap)).trans (congrArg (fun m : Mem => m.read p) (copy_args_memory t g.live)))
  have restored := return_admission caller loop.pc loop.text loop.live stack preserved g.ret g.saved
  exact ⟨⟨args, loop.placement.guard, loop.placement.data, loop.placement.back, restored.placed⟩, input, restored⟩

end Crypto.SHA512Update.X86_64
