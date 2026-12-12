import Proofs.BlsKeyValidatePoint.RISCVLaunch

set_option maxRecDepth 22000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def callerInput (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def callerOutput (s : CPU) : Region := ⟨s.reg 11#5, 144⟩

structure CallerMemory (s : CPU) : Prop where
  room : 2768 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputAlign : (s.reg 10#5).toNat % 8 = 0
  outputAlign : (s.reg 11#5).toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (callerOutput s).Valid
  stackInput : (fullStack s).Disjoint (callerInput s)
  stackOutput : (fullStack s).Disjoint (callerOutput s)
  outputInput : (callerOutput s).Disjoint (callerInput s)
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true

theorem full_stack_base {s : CPU} (h : CallerMemory s) :
    (fullStack s).base.toNat = (s.reg 2#5).toNat - 2768 :=
  BlsFpFromBytes.StandardRISCV64.stack_sub _ h.room

theorem full_stack_valid {s : CPU} (h : CallerMemory s) : (fullStack s).Valid := by
  unfold Region.Valid
  rw [full_stack_base h]
  change (s.reg 2#5).toNat - 2768 + 2768 ≤ 2^64
  have top := (s.reg 2#5).isLt
  omega

theorem parser_stack_nat {base : Addr} {s t : CPU} (h : CallerMemory s)
    (launch : ParserEntered base s t) :
    (t.reg 2#5).toNat = (s.reg 2#5).toNat - 272 := by
  rw [launch.stack]
  exact BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := h.room; omega)

theorem parser_regions {base : Addr} {s t : CPU} (launch : ParserEntered base s t) :
    BlsG1Uncompress.RISCV64.callerInput t = callerInput s ∧
    BlsG1Uncompress.RISCV64.callerOutput t = pointSlot s ∧
    BlsG1Uncompress.RISCV64.callerStack t = slice (fullStack s) 960 1536 := by
  refine ⟨?_, ?_, (stack_slices launch.stack).2⟩
  · simp only [BlsG1Uncompress.RISCV64.callerInput, callerInput, launch.input]
  · rw [BlsG1Uncompress.RISCV64.callerOutput, launch.scratch]
    rfl

theorem parser_memory {base : Addr} {s t u : CPU} (h : CallerMemory s)
    (launch : ParserEntered base s t) (regs : u.reg = t.reg)
    (reads : ∀ p, (callerInput s).Contains p ∨ (fullStack s).Contains p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true)
    (writes : ∀ p, (fullStack s).Contains p → u.mem.canWrite p 1 = s.mem.canWrite p 1) :
    BlsG1Uncompress.RISCV64.CallerMemory u ∧ BlsG1Uncompress.RISCV64.OutputWritable u := by
  have sp : u.reg 2#5 = t.reg 2#5 := congrFun regs _
  have ip : u.reg 10#5 = t.reg 10#5 := congrFun regs _
  have op : u.reg 11#5 = t.reg 11#5 := congrFun regs _
  obtain ⟨input, output, stack⟩ := parser_regions launch
  have inU : BlsG1Uncompress.RISCV64.callerInput u = callerInput s := by
    simpa only [BlsG1Uncompress.RISCV64.callerInput, ← ip] using input
  have outU : BlsG1Uncompress.RISCV64.callerOutput u = pointSlot s := by
    simpa only [BlsG1Uncompress.RISCV64.callerOutput, ← op] using output
  have stackU : BlsG1Uncompress.RISCV64.callerStack u = slice (fullStack s) 960 1536 := by
    simpa only [BlsG1Uncompress.RISCV64.callerStack, ← sp] using stack
  have valid := full_stack_valid h
  have inStack (p : Addr) (hp : (BlsG1Uncompress.RISCV64.callerStack u).Contains p) :
      (fullStack s).Contains p := by
    rw [stackU] at hp
    exact slice_inside _ 960 1536 valid (by change 960 + 1536 ≤ 2768; decide) (by decide) p hp
  have outStack (p : Addr) (hp : (BlsG1Uncompress.RISCV64.callerOutput u).Contains p) :
      (fullStack s).Contains p := by
    rw [outU] at hp
    exact slice_inside _ 2496 144 valid (by change 2496 + 144 ≤ 2768; decide) (by decide) p hp
  have spNat := parser_stack_nat h launch
  have align := h.stackAlign
  have room := h.room
  have scratch : t.reg 11#5 = t.reg 2#5 := by
    rw [launch.scratch, launch.stack]
    unfold pointSlot slice fullStack
    dsimp only
    bv_omega
  have readAt (p : Addr) (held : (callerInput s).Contains p ∨ (fullStack s).Contains p)
      (granted : s.mem.canRead p 1 = true) : u.mem.canRead p 1 = true := by
    exact reads p held granted
  have writeAt (p : Addr) (held : (fullStack s).Contains p)
      (granted : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
    exact (writes p held).trans granted
  refine ⟨⟨?_, ?_, ?_, ?_, inU ▸ h.inputValid, outU ▸ slice_valid _ 2496 144 valid (by change 2496 + 144 ≤ 2768; decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [sp, spNat]; omega
  · rw [sp, spNat]; omega
  · rw [ip, launch.input]; exact h.inputAlign
  · rw [op, scratch, spNat]; omega
  · intro p hp
    exact h.stackInput p ⟨inStack p hp.1, inU ▸ hp.2⟩
  · rw [stackU, outU]
    exact slices_disjoint _ 960 1536 2496 144 valid (by decide) (by change 2496 + 144 ≤ 2768; decide) (by decide) (by decide)
  · intro p hp
    exact h.stackInput p ⟨outStack p hp.1, inU ▸ hp.2⟩
  · intro p hp
    have hit : (callerInput s).Contains p := inU ▸ hp
    exact readAt p (Or.inl hit) (h.readInput p hit)
  · intro p hp
    exact readAt p (Or.inr (inStack p hp)) (h.readStack p (inStack p hp))
  · intro p hp
    exact writeAt p (inStack p hp) (h.writeStack p (inStack p hp))
  · intro p hp
    exact writeAt p (outStack p hp) (h.writeStack p (outStack p hp))

end Crypto.BlsKeyValidatePoint.RISCV64
