import Proofs.BlsPsi2.RISCVNegAdmission

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.Keccak256 (byteLength)

private theorem neg_frame_result {s : CPU} (b : Crypto.BlsFp2NegStandard.RISCV64.Boundary s) (p : Addr)
    (dst : ¬(Crypto.BlsFp2NegStandard.RISCV64.destination s).Contains p)
    (stk : ¬(Crypto.BlsFp2NegStandard.RISCV64.stack s).Contains p) :
    (Crypto.BlsFp2NegStandard.RISCV64.resultMemory s).cells p = s.mem.cells p := by
  have outputOutside : 96 ≤ (p-(Crypto.BlsFp2NegStandard.RISCV64.destination s).base).toNat :=
    caller_outside_delta _ b.dstValid p dst
  have stackOutside : 112 ≤ (p-(Crypto.BlsFp2NegStandard.RISCV64.stack s).base).toNat :=
    caller_outside_delta _ b.stackValid p stk
  calc
    _ = (Crypto.BlsFp2NegStandard.RISCV64.firstMemory s).cells p := by
      unfold Crypto.BlsFp2NegStandard.RISCV64.resultMemory
      exact writeWords_outside (Crypto.BlsFp2NegStandard.RISCV64.firstMemory s)
        ((Crypto.BlsFp2NegStandard.RISCV64.destination s).base+48#64)
        (nthWord (Crypto.BlsFp2NegStandard.RISCV64.subtracted s).c1) 6 p
        (Crypto.BlsFp2NegStandard.RISCV64.high_distance outputOutside)
    _ = (Crypto.BlsFp2Add.RISCV64.reservedMemory s).cells p := by
      unfold Crypto.BlsFp2NegStandard.RISCV64.firstMemory
      exact writeWords_outside _ _ _ 6 p (Nat.le_trans (by decide : 48 ≤ 96) outputOutside)
    _ = _ := by
      unfold Crypto.BlsFp2Add.RISCV64.reservedMemory
      exact writeWords_outside s.mem (Crypto.Poly1305.RISCV64.savedBase s)
        (fun i => s.reg (frameSlot i).register) 13 p
        (Nat.le_trans (by decide : 104 ≤ 112) stackOutside)

structure NegResult {base : Addr} (c : Invocation base) (s t : CPU) (events : List (List Access)) : Prop where
  run : Crypto.BlsFp2NegStandard.RISCV64.Path s s events t
  value : (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients t.mem (temporary (pointArea c.cpu).base).base).values =
    Crypto.BlsFp2Neg.reference (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients s.mem (affineArea (scratch c.cpu).base 1).base).bytes
  pc : t.pc = base+128#64
  stack : t.reg 2 = c.cpu.reg 2-304#64
  point : t.reg 9 = c.cpu.reg 10
  mask : t.reg 18 = finiteMask (finite c.cpu)
  outside : ∀ p, ¬(temporary (pointArea c.cpu).base).Contains p → ¬(negFrame c.cpu).Contains p →
    t.mem.cells p = s.mem.cells p

set_option maxRecDepth 14000 in
theorem neg_run {base : Addr} {c : Invocation base} {initial s : CPU} (e : NegEntry c initial s)
    (can : (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients s.mem (Crypto.BlsFp2NegStandard.RISCV64.left s).base).canonical) :
    NegResult c s (Crypto.BlsFp2NegStandard.RISCV64.execute s) (Crypto.BlsFp2NegStandard.RISCV64.observation s) := by
  have b := neg_boundary e can
  have actual := Crypto.BlsFp2NegStandard.RISCV64.run b (neg_placement e) (neg_permissions e)
  have serial := Crypto.BlsFp2NegStandard.RISCV64.serial s b
  let g := neg_geometry e
  have point : (Crypto.BlsFp2NegStandard.RISCV64.execute s).reg 9 = s.reg 9 := serial.restored 2
  have mask : (Crypto.BlsFp2NegStandard.RISCV64.execute s).reg 18 = s.reg 18 := serial.restored 3
  refine ⟨actual,?_,serial.pc.trans e.link,serial.stack.trans e.stack,point.trans e.point,mask.trans e.mask,?_⟩
  · rw [← e.dst,← e.src]
    change (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients (Crypto.BlsFp2NegStandard.RISCV64.execute s).mem
      (Crypto.BlsFp2NegStandard.RISCV64.destination s).base).values = _
    rw [serial.memory,Crypto.BlsFp2NegStandard.RISCV64.serial_words]
    exact Crypto.BlsFp2NegStandard.coefficients_reference _ can
  · intro p dp sp
    exact (congrArg (fun m : Arm64.Memory => m.cells p) serial.memory).trans
      (neg_frame_result b p (g.output.symm ▸ dp) (g.stack.symm ▸ sp))

theorem neg_retire {base : Addr} {c : Invocation base} {prior s t initial : CPU} {events}
    (entry : NegEntry c prior s) (r : NegResult c s t events)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    (agree : BorrowAgreement (scope base c.cpu).protected s initial)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m initial) :
    ∃ final actual, SailRun env tick m initial events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement (scope base c.cpu).protected t actual := by
  have held : Crypto.BlsFp2NegStandard.RISCV64.HoldsImage s (scope base c.cpu) := by
    refine ⟨fun i off fits => ?_⟩
    rw [neg_image_address (origin := c.cpu) entry.pc]
    exact image_held c (.negate i) off fits
  have rights := r.run.borrowed_accesses entry.ctx.authority
  obtain ⟨actual,scheduled,related⟩ := r.run.scheduled env tick (neg_placement entry) held agree rights
  have placement : Crypto.BlsFp2NegStandard.RISCV64.SailPlacement s (scope base c.cpu) := by
    refine ⟨held,fun i => ?_,ram⟩
    rw [neg_image_address (origin := c.cpu) entry.pc]
    exact (entry.ctx.mapped.sail (.negate i)).window
  obtain ⟨final,official,post,platform⟩ := scheduled.to_sail placement rights board state
  exact ⟨final,actual,official,post,platform,related⟩

end Crypto.BlsPsi2.RISCV64
