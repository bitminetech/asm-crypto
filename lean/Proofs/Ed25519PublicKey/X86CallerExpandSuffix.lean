import Proofs.Ed25519PublicKey.X86CallerExpandPrefix
import Proofs.Ed25519PublicKey.X86ExpandSuffixAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register savedOffset savedBase)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.X86_64 (savedReg)
open Crypto.Reference.SHA512Block (hashSeed)

structure ExpandSuffixData (s : Cpu) (seed : Vector UInt8 32) (before : Cpu) (returnPC : Val) : Prop where
  digest : ∀ j : Fin 64, s.mem.read (clampOutput s + BitVec.ofNat 64 j.val) = (hashSeed seed)[j.val].toBitVec
  stack : s.regs.get .rsp = before.regs.get .rsp - 120#64
  ret : s.mem.readSize .q (s.regs.get .rsp + 72#64 + 48#64) = returnPC
  registers : ∀ i : Fin 6,
    s.mem.readSize .q (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = before.regs.get (savedReg i)
  disjoint : ∀ j < 56, ∀ k : Fin 32,
    s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j ≠ clampOutput s + BitVec.ofNat 64 k.val

structure ExpandSuffixResult (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) (before : Cpu) (returnPC : Val) : Prop where
  path : LinkedPath windows base auth s (run expandRestore (run expandClamp s))
  stack : (run expandRestore (run expandClamp s)).regs.get .rsp = before.regs.get .rsp + 8#64
  ret : (run expandRestore (run expandClamp s)).rip = returnPC
  live : (run expandRestore (run expandClamp s)).ms = none
  registers : ∀ i : Fin 6,
    (run expandRestore (run expandClamp s)).regs.get (savedReg i) = before.regs.get (savedReg i)
  memory : (run expandRestore (run expandClamp s)).mem = (run expandClamp s).mem
  scalar : ∀ j : Fin 32, (run expandRestore (run expandClamp s)).mem.read
      (clampOutput s + BitVec.ofNat 64 j.val) = (prunedBytes (hashSeed seed))[j.val].toBitVec
  clamp : Nonempty (ExpandAccess windows (imageBase windows base .expand) auth s expandClamp)
  restore : Nonempty (ExpandAccess windows (imageBase windows base .expand) auth (run expandClamp s) expandRestore)
  restorePC : (run expandClamp s).rip = imageBase windows base .expand + 100#64
  restoreSP : (run expandClamp s).regs.get .rsp = s.regs.get .rsp

theorem clamp_keeps_byte {s : Cpu} (live : s.ms = none) (p : Val)
    (low : p ≠ clampOutput s) (high : p ≠ clampOutput s + 31#64) :
    (run expandClamp s).mem.read p = s.mem.read p := by
  rw [(clamp_effect s live).memory, clampedMemory]
  simp only [Mem.read_write_ne _ _ _ _ high, Mem.read_write_ne _ _ _ _ low]

private theorem clamp_keeps_frame {s : Cpu} (live : s.ms = none)
    (held : ∀ j < 56, ∀ k : Fin 32,
      s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j ≠ clampOutput s + BitVec.ofNat 64 k.val)
    (off : Nat) (inFrame : off + 8 ≤ 56) :
    (run expandClamp s).mem.readSize .q (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 off) =
    s.mem.readSize .q (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply clamp_keeps_byte live
  · simpa only [BitVec.add_zero] using held (off + j) (by omega) ⟨0, by decide⟩
  · exact held (off + j) (by omega) ⟨31, by decide⟩

private theorem clampLowPC (s : Cpu) (live : s.ms = none) : (step clampLow s).rip = s.rip + 3#64 := by
  simp [clampLow, atBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset]

private theorem clampAndPC (s : Cpu) (live : s.ms = none) : (step clampLastAnd s).rip = s.rip + 4#64 := by
  simp [clampLastAnd, atBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset]

private theorem clampOrPC (s : Cpu) (live : s.ms = none) : (step clampLastOr s).rip = s.rip + 4#64 := by
  simp [clampLastOr, atBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset]

private theorem clampPC (s : Cpu) (live : s.ms = none) : (run expandClamp s).rip = s.rip + 11#64 := by
  let a := step clampLow s
  let b := step clampLastAnd a
  let c := step clampLastOr b
  have h₁ : a.ms = none := by
    simp [a, clampLow, atBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset]
  have h₂ : b.ms = none := by
    simp only [b]
    generalize e : a = q at h₁ ⊢
    simp [clampLastAnd, atBase, step, Cpu.stopped, h₁, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg, Ea.addr, Ea.offset]
  change c.rip = _
  rw [show c.rip = _ from clampOrPC b h₂, show b.rip = _ from clampAndPC a h₁,
    show a.rip = _ from clampLowPC s live, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandSuffix_fromMemory {windows base auth s before seed returnPC}
    (entry : ExpandClampMemory windows (imageBase windows base .expand) auth s)
    (data : ExpandSuffixData s seed before returnPC) (link : canonical returnPC = true)
    (rights : ∀ j < 56, canonical (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j)) :
    ExpandSuffixResult windows base auth s seed before returnPC := by
  let u := run expandClamp s
  have clamp := clamp_effect s entry.live
  have placed := expandClamp_fromMemory entry
  have first := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment placed)
  have stepPC : u.rip = imageBase windows base .expand + 100#64 := by
    rw [clampPC s entry.live, entry.pc, BitVec.add_assoc]
    rfl
  have keep := clamp_keeps_frame entry.live data.disjoint
  have ret : u.mem.readSize .q (u.regs.get .rsp + 72#64 + 48#64) = returnPC := by
    rw [show u.regs.get .rsp = _ from clamp.stack]
    exact (keep 48 (by decide)).trans data.ret
  have canonicalLink : canonical (u.mem.readSize .q (u.regs.get .rsp + 72#64 + 48#64)) = true :=
    ret.symm ▸ link
  obtain ⟨events, trace⟩ := first
  have restored : ExpandReturnMemory windows (imageBase windows base .expand) auth u :=
    ⟨trace.keepsText entry.text entry.code, entry.code, stepPC, clamp.live, canonicalLink,
      fun j fit => by rw [show u.regs.get .rsp = _ from clamp.stack]; exact rights j fit⟩
  have done := expandReturn_fromMemory restored
  have final := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment done)
  have returned : run expandRestore u = restoredState u 72#64 4 :=
    caller_leave_execution u 72#64 4 clamp.live canonicalLink
  have view := restored_stack_and_link u 72#64 4
  refine ⟨LinkedPath.trans ⟨events, trace⟩ final, ?_, ?_, ?_, fun i => ?_, ?_, (fun j => ?_), ⟨placed⟩, ⟨done⟩, stepPC, clamp.stack⟩
  · rw [returned, view.1, show u.regs.get .rsp = _ from clamp.stack, data.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [returned, view.2.1]
    exact ret
  · rw [returned, Crypto.HMACSHA256.X86_64.restored_live u 72#64 4]
    exact clamp.live
  · rw [returned, restored_register, show u.regs.get .rsp = _ from clamp.stack]
    exact (keep _ (by have h := i.isLt; omega)).trans (data.registers i)
  · rw [returned, view.2.2]
  · rw [returned, view.2.2]
    exact clamp_reference s entry.live (hashSeed seed) data.digest j

end Crypto.Ed25519.PublicKey.X86_64
