import Proofs.BlsG2Decode.RISCVPath

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsG1Uncompress.RISCV64 (insn statusOp)
open Crypto.Poly1305.RISCV64 (savedOffset savedBase frameSlotAddress callerLeave PublicFlow)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_final_fetch)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells)

theorem saved_after_launch {base : Addr} {s t u : CPU} (h : CallerMemory s)
    (entry : ParserEntered base s t)
    (agree : BorrowAgreement (scopeAt base s).protected t u) : Saved s u := by
  intro p hit
  exact (agree.memory p (.inr (.inl (saved_inside h hit)))).symm.trans
    (congrArg (·.cells p) entry.memory)

theorem retire_finish {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (ok : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (if ok then 80 else 112))
    (h : Resources base initial) (code : ScheduledCode env riscvInstructions base s)
    (stack : s.reg 2#5 = initial.reg 2#5 - 416#64)
    (saved : Saved initial s)
    (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations (finish ok) s) n t ∧
      FinishResult initial s t ok ∧
      ∀ p, (scopeAt base initial).protected p → t.mem.cells p = s.mem.cells p := by
  have checked : checkFragment riscvInstructions (if ok then 80 else 112) (finish ok) = true := by
    cases ok <;> decide +kernel
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  obtain ⟨n,t,run,after,sys,agree,owned⟩ := retire_ambient_fragment checked pc align code
    (finish_data ok s (finish_read h.memory stack read))
    (finish_data ok (view (scopeAt base initial) s)
      (finish_read (s := s) h.memory stack (stack_read_view (base := base) read)))
    (finish_public ok rfl rfl) h.ram board state
  obtain ⟨abi, memory⟩ := finish_result ok h.memory stack saved h.link
  exact ⟨n, t, ⟨run, after, sys, owned⟩,
    ⟨(native_agree_reg agree _).trans abi.status, (native_agree_reg agree _).trans abi.stack,
      agree.pc.symm.trans abi.pc, fun slot hit => (native_agree_reg agree _).trans (abi.saved slot hit),
      (native_agree_reg agree _).trans abi.gp, (native_agree_reg agree _).trans abi.tp⟩,
    fun p held => (agree.memory p held).symm.trans (congrArg (·.cells p) memory)⟩

#print axioms saved_after_launch
#print axioms retire_finish

end Crypto.BlsG2Decode.RISCV64
