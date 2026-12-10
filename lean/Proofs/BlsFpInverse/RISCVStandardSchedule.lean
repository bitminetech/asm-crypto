import Proofs.BlsFpInverse.RISCVStandardTail
import Proofs.BlsFpPow.RISCVStandardLinkedSail
import Proofs.RISCV64.SailScheduling

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem schedule_owned_segment {authority : BorrowScope} {env : MemorySchedule authority.protected}
    {image : List (Array UInt8)} {ops : List Op} {s out t : CPU} {events : List (List Access)}
    (serial : Replay image s.pc s ops events out)
    (code : loaded image s.pc s) (placedCode : ChunkCodePlacement image s.pc s.mem)
    (codeHeld : ∀ j < byteLength image + 2, authority.protected (s.pc + BitVec.ofNat 64 j))
    (borrowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess authority (memoryEvent a))
    (ram : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    (tick : Nat)
    (agreement : BorrowAgreement authority.protected s t)
    (valid : (image.all fun data => (decodeChunk data).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine t) :
    ∃ final actual, Crypto.BlsFpPow.RISCV64.Standard.ProductSail env tick machine t events final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement authority.protected out actual := by
  have within : ∀ e ∈ events, ∀ a ∈ e, a.Within authority.protected := by
    intro e present a member
    exact within_scope (borrowed e present a member)
  obtain ⟨actual, scheduled, same⟩ := serial.scheduled env tick agreement within
    (fun i h => codeHeld i (by omega))
  have loaded : loaded image s.pc t := by
    intro j fit
    have cell := agreement.memory _ (codeHeld j (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (code j fit)
  have placed : ChunkCodePlacement image s.pc t.mem := by
    refine ⟨placedCode.window, ?_, placedCode.packed⟩
    rw [← canExec_cells_eq s.mem t.mem _ _ (fun j fit => agreement.memory _ (codeHeld j fit))]
    exact placedCode.executable
  have executable (tag : Nat) (cpu : CPU) (grant : cpu.mem.canExec s.pc (byteLength image + 2) = true) :
      (env.advance tag cpu).canExec s.pc (byteLength image + 2) = true := by
    rw [← canExec_cells_eq cpu.mem (env.advance tag cpu) _ _ (fun j fit => env.preserves tag cpu _ (codeHeld j fit))]
    exact grant
  have facts := scheduled.placement loaded placed (fun j fit => codeHeld j (by omega))
    executable ram
  obtain ⟨final, run, view, preserved⟩ := scheduled.to_sail facts valid certificate board related
  exact ⟨final, actual, run, view, preserved, same⟩

theorem schedule_segment {authority : BorrowScope} {env : MemorySchedule authority.protected}
    {image : List (Array UInt8)} {ops : List Op} {s out t : CPU} {events : List (List Access)}
    (segment : SegmentAccess image ops s out) (serial : Replay image s.pc s ops events out)
    (rights : ScopedPermissions authority s.mem) (tick : Nat)
    (agreement : BorrowAgreement authority.protected s t)
    (valid : (image.all fun data => (decodeChunk data).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine t) :
    ∃ final actual, Crypto.BlsFpPow.RISCV64.Standard.ProductSail env tick machine t events final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement authority.protected out actual := by
  have codeHeld (j : Nat) (inside : j < byteLength image + 2) :
      authority.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp segment.placement.executable j inside)
  have borrowed := serial.borrowed_accesses rights
  have within : ∀ e ∈ events, ∀ a ∈ e, a.Within authority.protected := by
    intro e present a member
    exact within_scope (borrowed e present a member)
  obtain ⟨actual, scheduled, same⟩ := serial.scheduled env tick agreement within
    (fun i h => codeHeld i (by omega))
  have loaded : loaded image s.pc t := by
    intro j fit
    have cell := agreement.memory _ (codeHeld j (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (segment.imageBytes j fit)
  have placed : ChunkCodePlacement image s.pc t.mem := by
    refine ⟨segment.placement.window, ?_, segment.placement.packed⟩
    rw [← canExec_cells_eq s.mem t.mem _ _ (fun j fit => agreement.memory _ (codeHeld j fit))]
    exact segment.placement.executable
  have executable (tag : Nat) (cpu : CPU) (grant : cpu.mem.canExec s.pc (byteLength image + 2) = true) :
      (env.advance tag cpu).canExec s.pc (byteLength image + 2) = true := by
    rw [← canExec_cells_eq cpu.mem (env.advance tag cpu) _ _ (fun j fit => env.preserves tag cpu _ (codeHeld j fit))]
    exact grant
  have facts := scheduled.placement loaded placed (fun j fit => codeHeld j (by omega))
    executable (segment.dataRAM events serial)
  obtain ⟨final, run, view, preserved⟩ := scheduled.to_sail facts valid certificate board related
  exact ⟨final, actual, run, view, preserved, same⟩

theorem schedule_link_enclosing {base : Addr} (c : Invocation base)
    {authority : BorrowScope} (included : ∀ p, (scope base c.cpu).protected p → authority.protected p)
    {env : MemorySchedule authority.protected} (tick : Nat) {s : CPU}
    (agreement : BorrowAgreement authority.protected (entered c.cpu) s)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine s) :
    ∃ final actual, stepScalar.run (resumeRAM machine (env.advance tick s)) =
        .ok (some linkInstruction) final ∧
      actual = linkStep (s.write (env.advance tick s)) ∧ StateAgrees final actual ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement authority.protected (powerEntry c.cpu) actual := by
  let live := s.write (env.advance tick s)
  let resumed := resumeRAM machine (env.advance tick s)
  have liveScope : BorrowAgreement authority.protected (entered c.cpu) live :=
    agreement.trans ⟨rfl, rfl, env.preserves tick s⟩
  have pc : live.pc = base + 46#64 := liveScope.pc.symm.trans ((prepare c.cpu).pc.trans (by rw [c.pc]))
  have incEven : live.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, c.codeAligned]
    decide
  have contains (j : Nat) (fits : j < byteLength riscvInstructions + 2) :
      (inverseArea base).Contains (base + BitVec.ofNat 64 j) :=
    Crypto.ARM64.Imported.caller_region_contains_offset (inverseArea base) c.inversePlacement.window.noWrap j fits
  have held (j : Nat) (fits : j < byteLength riscvInstructions + 2) :
      authority.protected (base + BitVec.ofNat 64 j) := included _ (.inl (.inl (contains j fits)))
  have incoming (j : Nat) (fits : j < byteLength riscvInstructions + 2) :
      c.cpu.mem.cells (base + BitVec.ofNat 64 j) = live.mem.cells (base + BitVec.ofNat 64 j) := by
    have before := prelude_bytes c (base + BitVec.ofNat 64 j)
      (fun h => c.separated _ (.inr h) (.inl (contains j fits)))
    rw [power_memory] at before
    exact before.symm.trans (liveScope.memory _ (held j fits))
  have loaded : loaded riscvInstructions base live := by
    intro j fit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (incoming j (by omega)).symm)).trans (c.inverseCode j fit)
  have place : ChunkCodePlacement riscvInstructions base live.mem := by
    refine ⟨c.inversePlacement.window, ?_, c.inversePlacement.packed⟩
    rw [← canExec_cells_eq c.cpu.mem live.mem _ _ incoming]
    exact c.inversePlacement.executable
  have liveView : StateAgrees resumed live := resumeRAM_registers machine s _ related.regs
  have resumedSystem : SystemRegistersAgree machine resumed := fun _ _ => rfl
  obtain ⟨final, retire, view, stable⟩ :=
    linked_sail_step pc incEven loaded place (board.of_system resumedSystem) liveView
  have agreement_step {x y : CPU} (same : BorrowAgreement authority.protected x y) :
      BorrowAgreement authority.protected (linkStep x) (linkStep y) := by
    have link : x.reg 1#5 = y.reg 1#5 := by unfold CPU.reg; rw [same.registers]
    unfold linkStep
    refine ⟨?_, ?_, same.memory⟩
    · change (x.reg 1#5 + _) &&& _ = (y.reg 1#5 + _) &&& _
      rw [link]
    · simp only [CPU.put, same.pc, same.registers]
  have legal := link_effect c.cpu (c.pc.symm ▸ c.codeAligned)
  refine ⟨final, linkStep live, retire, rfl, view, resumedSystem.trans stable, ?_⟩
  rw [← legal]
  exact agreement_step liveScope

theorem schedule_link {base : Addr} (c : Invocation base)
    {env : MemorySchedule (scope base c.cpu).protected} (tick : Nat) {s : CPU}
    (agreement : BorrowAgreement (scope base c.cpu).protected (entered c.cpu) s)
    {machine : Machine} (board : ScalarBoard machine) (related : StateAgrees machine s) :
    ∃ final actual, stepScalar.run (resumeRAM machine (env.advance tick s)) =
        .ok (some linkInstruction) final ∧
      actual = linkStep (s.write (env.advance tick s)) ∧ StateAgrees final actual ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected (powerEntry c.cpu) actual :=
  schedule_link_enclosing c (fun _ h => h) tick agreement board related

end Crypto.BlsFpInverse.RISCV64.Standard
