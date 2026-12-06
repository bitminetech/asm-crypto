import Proofs.BlsFp6Inverse.ARMEntry
import Proofs.BlsFp6Inverse.Coefficient
import Proofs.BlsFp6Mul.ARMChild
import Proofs.BlsFp2Inverse.ARMStage

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsFp6Mul (reduced)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

structure Context (base : Address) (origin now : State) : Prop where
  loaded : ∀ i, (imageAt base i).CodeLoaded now.mem
  read : ∀ p, origin.mem.canRead p 1 = true → now.mem.canRead p 1 = true
  write : ∀ p, origin.mem.canWrite p 1 = true → now.mem.canWrite p 1 = true
  constants : ∀ p, constantMember base p → now.mem.cells p = origin.mem.cells p

theorem initial_context {base : Address} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨c.loaded, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩

theorem Context.advance {base : Address} {origin s t : State} {events}
    (ctx : Context base origin s) (walk : LinkedExecution (imageAt base) s events t)
    (kept : ∀ p, constantMember base p → t.mem.cells p = s.mem.cells p) :
    Context base origin t :=
  ⟨fun i => walk.keeps_code (ctx.loaded i),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_read walk p 1 (ctx.read p allowed),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_write walk p 1 (ctx.write p allowed),
    fun p member => (kept p member).trans (ctx.constants p member)⟩

theorem Context.readOperand {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (a : Operand) (usable : a.group ≠ .result)
    (p : Address) (held : (a.region (layout c.cpu)).Contains p) : s.mem.canRead p 1 = true := by
  have inside := a.inside (valid_layout c) held
  apply ctx.read
  cases which : a.group
  · exact c.readInput p (by simpa only [inputArea, outputArea, which] using inside)
  · exact c.readStack p (work_inside c p (by simpa only [inputArea, outputArea, which] using inside))
  · exact (usable which).elim

theorem Context.writeOperand {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (a : Operand) (writable : a.group ≠ .input)
    (p : Address) (held : (a.region (layout c.cpu)).Contains p) : s.mem.canWrite p 1 = true := by
  have inside := a.inside (valid_layout c) held
  apply ctx.write
  cases which : a.group
  · exact (writable which).elim
  · exact c.writeStack p (work_inside c p (by simpa only [inputArea, outputArea, which] using inside))
  · exact c.writeOutput p (by simpa only [inputArea, outputArea, which] using inside)

theorem nested_frame (s : State) : (layout s).child = ⟨(layout s).workBase - 1168#64, 1168⟩ := by
  change (⟨s.sp - 1744#64 + 0#64, 1168⟩ : Region) = ⟨s.sp - 576#64 - 1168#64, 1168⟩
  rw [BitVec.add_zero, BitVec.sub_sub]
  rfl

def childFrame (s : State) (bytes : Nat) : Region := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩

theorem child_frame_eq {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1168) :
    childFrame s bytes = slice (layout c.cpu).child (1168 - bytes) bytes := by
  unfold childFrame slice
  rw [nested_frame, held.work]
  have offset : BitVec.ofNat 64 (1168 - bytes) + BitVec.ofNat 64 bytes = 1168#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  simp only [Region.mk.injEq, and_true]
  bv_omega

theorem child_frame_valid {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1168) (positive : 0 < bytes) :
    (childFrame s bytes).Valid := by
  rw [child_frame_eq c held bytes fits]
  exact slice_valid _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1744; decide))
    (by change 1168 - bytes + bytes ≤ 1168; omega) positive

theorem child_frame_inside {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1168) (positive : 0 < bytes) (p : Address)
    (member : (childFrame s bytes).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_frame_eq c held bytes fits] at member
  exact slice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1744; decide))
    (by change 1168 - bytes + bytes ≤ 1168; omega) positive p member

theorem writable_op {base : Address} (c : Invocation base) (op : Operand) (allowed : op.group ≠ .input)
    (p : Address) (member : (op.region (layout c.cpu)).Contains p) : (scope base c.cpu).exclusive p := by
  have inside := op.inside (valid_layout c) member
  cases group : op.group
  · exact (allowed group).elim
  · exact .inr (work_inside c p (group ▸ inside))
  · exact .inl (by simpa only [outputArea, group] using inside)

theorem work_aligned {base : Address} (c : Invocation base) {s : State} (h : Pointers c.cpu s) :
    s.spAligned = true := by
  rw [State.spAligned, h.work]
  change ((c.cpu.sp - 576#64) &&& 15#64 == 0#64) = true
  rw [Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 576#64 (eq_of_beq c.alignedSP) (by decide)]
  decide

private theorem offset_aligned (op : Operand) : op.offset % 8 = 0 := by
  cases op <;> rename_i i <;> fin_cases i <;> decide

theorem address_aligned {base : Address} (c : Invocation base) (op : Operand) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).workBase.toNat % 8 = 0 := by
    have h := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 576#64 (eq_of_beq c.alignedSP) (by decide)
    have hnat := congrArg BitVec.toNat h
    change ((c.cpu.sp - 576#64).toNat &&& (2^4 - 1)) = 0 at hnat
    rw [Nat.and_two_pow_sub_one_eq_mod] at hnat
    change (c.cpu.sp - 576#64).toNat % 8 = 0
    omega
  have alignedBase : ((layout c.cpu).group op.group).base.toNat % 8 = 0 := by
    cases op.group
    · exact c.alignedInput
    · exact alignedWork
    · exact c.alignedOutput
  rw [Operand.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, alignedBase, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), offset_aligned]

private theorem saved_index (r : BitVec 5) (bound : 19 ≤ r.toNat ∧ r.toNat ≤ 29) :
    ∃ i : Fin 12, savedRegister i.val = .gpr r := by
  by_cases last : r.toNat = 29
  · have eq : r = 29#5 := BitVec.eq_of_toNat_eq last
    exact ⟨0, by rw [eq]; rfl⟩
  · refine ⟨⟨r.toNat - 17, by omega⟩, ?_⟩
    simp only [savedRegister]
    split <;> try omega
    split <;> try omega
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem register_frame_of_saved {s t : State}
    (aux : RegisterFrame (fun n => n == 18) s t)
    (savedWords : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform s t := by
  refine ⟨?_, aux.vectors, aux.fpsr, aux.threadPointer⟩
  intro r held
  have bounds : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  by_cases first : r.toNat = 18
  · exact aux.regs r (beq_iff_eq.mpr first)
  · obtain ⟨i, eq⟩ := saved_index r ⟨by omega, bounds.2⟩
    rw [← eq]
    exact savedWords i

structure ChildResult (base : Address) (origin entry out : State)
    (site : Site) (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) entry events out
  step : Step (read (layout origin)) site entry.mem out.mem
  outside : ∀ p, ¬(layout origin).child.Contains p →
    ¬((Operand.work site.output).region (layout origin)).Contains p → out.mem.cells p = entry.mem.cells p
  returnPC : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  registers : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform entry out

theorem ChildResult.pointers {base : Address} {origin entry out : State} {site events}
    (result : ChildResult base origin entry out site events) (before : Pointers origin entry) :
    Pointers origin out :=
  ⟨(result.registers.regs 20#5 (by decide)).trans before.input,
    (result.registers.regs 19#5 (by decide)).trans before.result, result.stack.trans before.work⟩

end Crypto.BlsFp6Inverse.ARM64
