import Proofs.BlsKeyValidatePoint.RISCVPath

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsG1Uncompress.RISCV64 (read_region insn statusOp)
open Crypto.Poly1305.RISCV64 (savedOffset savedBase frameSlotAddress callerLeave PublicFlow)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_final_fetch)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells)

def savedImage (s : CPU) : CPU :=
  s.write (writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13)

def Saved (s t : CPU) : Prop := RegionCells (savedSlot s) (savedImage s) t

theorem saved_after_launch {base : Addr} {s t u : CPU} (h : CallerMemory s)
    (entry : ParserEntered base s t)
    (agree : BorrowAgreement (scopeAt base s).protected t u) : Saved s u := by
  intro p hit
  exact (agree.memory p (.inr (.inl (saved_inside h hit)))).symm.trans
    (congrArg (·.cells p) entry.memory)

theorem frame_word {initial s : CPU} (h : CallerMemory initial) (saved : Saved initial s)
    (sp : s.reg 2#5 = initial.reg 2#5 - 272#64) (slot : FrameSlot) (member : slot ∈ frameSlots) :
    s.mem.read64 (frameSlotAddress 160 s slot) = initial.reg slot.register := by
  have addr : frameSlotAddress 160 s slot =
      (savedSlot initial).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [frameSlotAddress, sp, saved_address]
    simp only [savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  have index := slot_index_bound slot member
  have fixed : slot = frameSlot slot.index := by
    have all : ∀ a ∈ frameSlots, a = frameSlot a.index := by decide +kernel
    exact all slot member
  have same := saved.word (saved_valid h) (8 * slot.index) (by change 8 * slot.index + 8 ≤ 104; omega)
  rw [addr, same]
  rw [saved_address]
  exact (writeWords_word initial.mem (savedBase initial) (fun i => initial.reg (frameSlot i).register) 13
    slot.index index (by decide)).trans (congrArg (fun f : FrameSlot => initial.reg f.register) fixed.symm)

theorem finish_read {s initial : CPU} {m : Crypto.RISCV64.Memory} (h : CallerMemory initial)
    (sp : s.reg 2#5 = initial.reg 2#5 - 272#64)
    (read : ∀ p, (fullStack initial).Contains p → m.canRead p 1 = true) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 160 slot) .double).permitted m = true := by
  intro slot member
  have addr : s.reg 2#5 + savedOffset 160 slot = savedBase initial + BitVec.ofNat 64 (8 * slot.index) := by
    rw [sp]
    simp only [savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr, stack_slot_address]
  refine read_region _ _ (full_stack_valid h) read .double _ ?_ (full_stack_aligned h) ?_
  · have := slot_index_bound slot member
    change 2656 + 8 * slot.index + 8 ≤ 2768
    omega
  · change (2656 + 8 * slot.index) % 8 = 0
    omega

theorem finish_data (ok : Bool) (s : CPU)
    (read : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 160 slot) .double).permitted s.mem = true) :
    DataGrants (finish ok) s := by
  rw [finish, show statusOp ok :: List.map Op.core (callerLeave 160) =
    [statusOp ok] ++ List.map Op.core (callerLeave 160) from rfl, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨DataGrants.no_memory _ _ (by cases ok <;> decide +kernel), ?_⟩
  apply Crypto.AES128CTR.RISCV64.caller_leave_data
  have sp : (runDecoded [statusOp ok] s).reg 2#5 = s.reg 2#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  have mem : (runDecoded [statusOp ok] s).mem = s.mem := by cases ok <;> rfl
  simpa only [sp, mem] using read

theorem finish_public (ok : Bool) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (finish ok) s = observations (finish ok) t := by
  let front := (finish ok).take 15
  let last : Op := insn .ret 2
  have parts : finish ok = front ++ [last] := by cases ok <;> decide +kernel
  rw [parts]
  apply public_final_fetch (known := [2#5])
  · cases ok <;> decide +kernel
  · exact ⟨pc, fun r h => by rw [List.mem_singleton.mp h]; exact sp⟩
  · intro u
    rfl

structure FinishResult (initial s out : CPU) (ok : Bool) : Prop where
  status : out.reg 10#5 = (if ok then 0#64 else 5#64)
  stack : out.reg 2#5 = initial.reg 2#5
  pc : out.pc = initial.reg 1#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register
  gp : out.reg 3#5 = s.reg 3#5
  tp : out.reg 4#5 = s.reg 4#5

theorem retire_finish {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (ok : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (if ok then 106 else 138))
    (h : Resources base initial) (code : ScheduledCode env riscvInstructions base s)
    (stack : s.reg 2#5 = initial.reg 2#5 - 272#64)
    (saved : Saved initial s)
    (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations (finish ok) s) n t ∧
      FinishResult initial s t ok ∧
      ∀ p, (scopeAt base initial).protected p → t.mem.cells p = s.mem.cells p := by
  have checked : checkFragment riscvInstructions (if ok then 106 else 138) (finish ok) = true := by
    cases ok <;> decide +kernel
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  obtain ⟨n,t,run,after,sys,agree,owned⟩ := retire_ambient_fragment checked pc align code
    (finish_data ok s (finish_read h.memory stack read))
    (finish_data ok (view (scopeAt base initial) s)
      (finish_read (s := s) h.memory stack (stack_read_view (base := base) read)))
    (finish_public ok rfl rfl) h.ram board state
  have abi := returned_effect ok s
  have savedReg (slot : FrameSlot) (member : slot ∈ frameSlots) :
      (returned ok s).reg slot.register = initial.reg slot.register :=
    (returned_saved ok s slot member).trans (frame_word h.memory saved stack slot member)
  have link : s.mem.read64 (s.reg 2#5 + 160#64) = initial.reg 1#5 :=
    frame_word h.memory saved stack ⟨0,1#5⟩ (by decide +kernel)
  have mask : initial.reg 1#5 &&& ~~~(1#64) = initial.reg 1#5 := Crypto.HMACSHA256.RISCV64.aligned_link _ h.link
  have gp : (returned ok s).reg 3#5 = s.reg 3#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  have tp : (returned ok s).reg 4#5 = s.reg 4#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  exact ⟨n,t,⟨run,after,sys,owned⟩,⟨(native_agree_reg agree _).trans abi.1,
    (native_agree_reg agree _).trans (abi.2.1.trans (by rw [stack]; bv_omega)),
    agree.pc.symm.trans ((returned_address ok s).trans (by rw [link, mask])),
    fun slot member => (native_agree_reg agree _).trans (savedReg slot member),
    (native_agree_reg agree _).trans gp, (native_agree_reg agree _).trans tp⟩,
    fun p held => (agree.memory p held).symm.trans (congrArg (·.cells p) abi.2.2)⟩

end Crypto.BlsKeyValidatePoint.RISCV64
