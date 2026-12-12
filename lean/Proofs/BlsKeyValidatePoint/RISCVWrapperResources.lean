import Proofs.BlsKeyValidatePoint.RISCVAmbient

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ScheduledCode)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem)
open Crypto.BlsG1Uncompress.RISCV64 (read_region write_region)
open Crypto.Poly1305.RISCV64 (savedOffset reservedStack savedBase PublicFlow)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)

theorem full_stack_aligned {s : CPU} (h : CallerMemory s) :
    (fullStack s).base.toNat % 8 = 0 := by
  rw [full_stack_base h]
  have := h.stackAlign
  have := h.room
  omega

theorem stack_write_view {base : Addr} {s t : CPU}
    (w : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true) :
    ∀ p, (fullStack s).Contains p → (view (scopeAt base s) t).mem.canWrite p 1 = true :=
  fun p h => BlsG1Uncompress.RISCV64.view_write_byte (Or.inl h) (w p h)

theorem stack_read_view {base : Addr} {s t : CPU}
    (r : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true) :
    ∀ p, (fullStack s).Contains p → (view (scopeAt base s) t).mem.canRead p 1 = true :=
  fun p h => BlsG1Uncompress.RISCV64.view_read_byte (Or.inr (Or.inl h)) (r p h)

theorem slot_index_bound (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) (member : slot ∈ frameSlots) :
    slot.index < 13 := by
  have all : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  exact all slot member

theorem stack_slot_address (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) :
    savedBase s + BitVec.ofNat 64 (8 * slot.index) =
      (fullStack s).base + BitVec.ofNat 64 (2656 + 8 * slot.index) := by
  rw [← saved_address s]
  simp only [savedSlot, slice, BitVec.ofNat_add]
  bv_omega

theorem launch_write {s : CPU} {m : Crypto.RISCV64.Memory}
    (h : CallerMemory s) (grant : ∀ p, (fullStack s).Contains p → m.canWrite p 1 = true) :
    ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 160 + savedOffset 160 slot) .double).permitted m = true := by
  intro slot member
  have addr : reservedStack s 160 + savedOffset 160 slot = savedBase s + BitVec.ofNat 64 (8 * slot.index) := by
    simp only [reservedStack, savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr, stack_slot_address]
  exact write_region _ _ (full_stack_valid h) grant .double _ (by
    have := slot_index_bound slot member
    change 2656 + 8 * slot.index + 8 ≤ 2768
    omega) (full_stack_aligned h) (by change (2656 + 8 * slot.index) % 8 = 0; omega)

theorem retire_parser_launch {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {machine : Machine} {tick : Nat} (pc : s.pc = base) (h : Resources base s)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final entered, NativeRun env tick machine s (observations parserLaunch s) final entered ∧
      StateAgrees final entered ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (runDecoded parserLaunch s) entered ∧
      ∀ e ∈ observations parserLaunch s, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  exact retire_ambient_fragment launch_fragments.1 (by simpa using pc) align
    (h.wrapperAt env (fun _ _ => rfl))
    (parser_launch_grants s (launch_write h.memory h.memory.writeStack))
    (parser_launch_grants _ (launch_write (s := s) h.memory (stack_write_view (base := base) h.memory.writeStack)))
    (parser_launch_public rfl rfl) h.ram board state

theorem routes_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [parserGuard] s = observations [parserGuard] t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

theorem subgroup_launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations subgroupLaunch s = observations subgroupLaunch t :=
  (public_fragment (ops := subgroupLaunch) (known := [2#5, 0#5]) (selected := []) (by decide +kernel)
    ⟨pc, fun r member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact sp
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩).1

theorem subgroup_routes_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations [subgroupFlag, subgroupGuard] s = observations [subgroupFlag, subgroupGuard] t := by
  change [[Access.fetch s.pc 2, Access.read (s.reg 2#5 + 144#64) .double], [Access.fetch (s.pc + 2#64) 4]] =
    [[Access.fetch t.pc 2, Access.read (t.reg 2#5 + 144#64) .double], [Access.fetch (t.pc + 2#64) 4]]
  rw [pc, sp]

end Crypto.BlsKeyValidatePoint.RISCV64
