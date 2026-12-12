import Proofs.BlsKeyValidatePoint.RISCVFinish

set_option maxRecDepth 22000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes SamePublic readPoint)
open Crypto.BlsFp12Conjugate (slice slices_disjoint slice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Pending (base : Addr) (initial s : CPU) : Prop where
  stack : s.reg 2#5 = initial.reg 2#5 - 272#64
  destination : s.reg 18#5 = initial.reg 11#5
  gp : s.reg 3#5 = initial.reg 3#5
  tp : s.reg 4#5 = initial.reg 4#5
  saved : Saved initial s
  outside : ∀ p, (scopeAt base initial).protected p → ¬(fullStack initial).Contains p →
    s.mem.cells p = initial.mem.cells p

theorem Pending.advance {base : Addr} {initial s t : CPU} (hold : Pending base initial s)
    (h : CallerMemory initial)
    (stack : t.reg 2#5 = s.reg 2#5) (dst : t.reg 18#5 = s.reg 18#5)
    (gp : t.reg 3#5 = s.reg 3#5) (tp : t.reg 4#5 = s.reg 4#5)
    (memory : ∀ p, (scopeAt base initial).protected p →
      (¬(fullStack initial).Contains p ∨ (savedSlot initial).Contains p) →
      t.mem.cells p = s.mem.cells p) :
    Pending base initial t :=
  ⟨stack.trans hold.stack,dst.trans hold.destination,gp.trans hold.gp,tp.trans hold.tp,
    fun p hit => (memory p (.inr (.inl (saved_inside h hit))) (.inr hit)).trans (hold.saved p hit),
    fun p held outside => (memory p held (.inl outside)).trans (hold.outside p held outside)⟩

theorem pending_launch {base : Addr} {s u : CPU} (h : CallerMemory s) (pc : s.pc = base)
    (agree : BorrowAgreement (scopeAt base s).protected (runDecoded parserLaunch s) u) :
    Pending base s u := by
  have entry := launch_parser_effect pc
  refine ⟨(native_agree_reg agree _).trans entry.stack, (native_agree_reg agree _).trans entry.output, ?_, ?_,
    saved_after_launch h entry agree, ?_⟩
  · exact (native_agree_reg agree _).trans (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  · exact (native_agree_reg agree _).trans (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  · intro p held outside
    exact (agree.memory p held).symm.trans
      (capture_outside h entry p (fun hit => outside (saved_inside h hit)))

theorem parser_work_limit {base : Addr} {s u : CPU} {scope : BorrowScope}
    (called : ParserCall base s u scope) (h : CallerMemory s) (p : Addr)
    (hit : (BlsG1Uncompress.RISCV64.scope (parserBase base) u).exclusive p) :
    (fullStack s).Contains p ∧ ¬(savedSlot s).Contains p := by
  have valid := full_stack_valid h
  have scratch : BlsG1Uncompress.RISCV64.callerOutput u = pointSlot s := by
    rw [BlsG1Uncompress.RISCV64.callerOutput, called.result]
    rfl
  rcases hit with stack | result
  · change (BlsG1Uncompress.RISCV64.callerStack u).Contains p at stack
    rw [(stack_slices called.stack).2] at stack
    exact ⟨slice_inside _ 960 1536 valid (by change 2496 ≤ 2768; decide) (by decide) p stack,
      fun hit => slices_disjoint _ 960 1536 2656 104 valid (by decide) (by change 2760 ≤ 2768; decide)
        (by decide) (by decide) p ⟨stack,hit⟩⟩
  · change (BlsG1Uncompress.RISCV64.callerOutput u).Contains p at result
    rw [scratch] at result
    exact ⟨slice_inside _ 2496 144 valid (by change 2640 ≤ 2768; decide) (by decide) p result,
      fun hit => slices_disjoint _ 2496 144 2656 104 valid (by decide) (by change 2760 ≤ 2768; decide)
        (by decide) (by decide) p ⟨result,hit⟩⟩

theorem lifted_access {a b : BorrowScope} {event : Crypto.Baseline.AccessEvent}
    (read : ∀ p, a.protected p → b.protected p) (write : ∀ p, a.exclusive p → b.exclusive p)
    (h : CallAccess a event) : CallAccess b event :=
  ⟨fun p h' => read p (h.1 p h'),fun p h' => write p (h.2.1 p h'),h.2.2.1,h.2.2.2⟩

structure ParserExit (base : Addr) (initial out : CPU) : Prop where
  pending : Pending base initial out
  pc : out.pc = base + 38#64
  status : out.reg 10#5 = BlsG1Uncompress.status (callerBytes initial)
  scratch : ∀ point, BlsG1Uncompress.reference (callerBytes initial) = some point →
    readPoint out.mem (pointSlot initial).base = point

theorem parser_exit {base : Addr} {initial s t : CPU}
    {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)}
    (h : CallerMemory initial) (called : ParserCall base initial s (scopeAt base initial))
    (pending : Pending base initial s) (native : NativeRun env tick m s events n t)
    (done : BlsG1Uncompress.RISCV64.SailResult (parserBase base) s (restrictSchedule env called.protected) tick m events n t) :
    Path (scopeAt base initial) env tick m s events n t ∧ ParserExit base initial t := by
  refine ⟨⟨native,done.final,done.system,fun e he a ha =>
    lifted_access called.protected called.exclusive (done.owned e he a ha)⟩, ?_⟩
  have keep (p : Addr) (held : (scopeAt base initial).protected p)
      (outside : ¬(fullStack initial).Contains p ∨ (savedSlot initial).Contains p) :
      t.mem.cells p = s.mem.cells p :=
    native.frame p held (fun e he a ha hit => by
      have area := parser_work_limit called h p ((done.owned e he a ha).2.1 p hit)
      exact outside.elim (fun no => no area.1) area.2)
  have dst : t.reg 18#5 = s.reg 18#5 := done.abi.saved ⟨3,by decide⟩
  refine ⟨pending.advance h done.result.stack dst (done.fixed _ (.inl rfl)) (done.fixed _ (.inr rfl)) keep,
    ?_, ?_, ?_⟩
  · rw [done.abi.address, called.link]
    have half : (base + 38#64).toNat % 2 = 0 := by
      have halfParser := called.image.aligned .wrapper
      change (parserBase base).toNat % 2 = 0 at halfParser
      unfold parserBase at halfParser
      bv_omega
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ half
  · rw [done.result.status, called.bytes]
  · intro point yes
    rw [← called.result]
    exact done.result.coordinates point (called.bytes.symm ▸ yes)

end Crypto.BlsKeyValidatePoint.RISCV64
