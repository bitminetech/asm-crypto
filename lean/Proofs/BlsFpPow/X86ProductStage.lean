import Proofs.BlsFpPow.X86ProductMemory

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (Words modulus)

private theorem product_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

theorem Native.keeps_unwritable {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native base a s events t) (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | done => rfl
  | wrapper front _ ih => exact ih.trans (front.keeps_unwritable p unwritable)
  | product front _ ih => exact ih.trans (product_unwritable front p unwritable)

theorem Native.keeps_code {base address : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native base a s events t) {bytes : List (Array UInt8)}
    (rights : CodeAuthority bytes address a) (code : loaded bytes address s) : loaded bytes address t := by
  intro j valid
  have forbidden := rights.separate _ (rights.code j valid).2
  exact (congrArg UInt8.ofBitVec (run.keeps_unwritable _ forbidden)).trans (code j valid)

private theorem result_region {base : Val} {c : Invocation base} {site : Site} {s : Cpu} {d x y : Slot}
    (args : ProductOperands c site s d x y) :
    Crypto.BlsFpMul.X86_64.resultRegion (entryState base site s) = slot c.cpu d := by
  change Region.mk ((s.regs.set .rsp (innerStack s)).get .rdi) 48 = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi), args.output]
  rfl

private theorem scratch_in_multiplicationFrame {base : Val} (c : Invocation base) {p : Val}
    (inside : (childSave c.cpu).Contains p) : (multiplicationFrame c.cpu).Contains p := by
  have subset := Crypto.HMACSHA256.regionSlice_inside (multiplicationFrame c.cpu) 0 56 (child_stack_valid c)
    (by change 0 + 56 ≤ 64; decide) p
  exact subset (by simpa [childSave, multiplicationFrame, Crypto.HMACSHA256.regionSlice] using inside)

theorem ProductResult.preserves_region {base : Val} {c : Invocation base} {site : Site}
    {s t : Cpu} {answer : Words} {d x y : Slot} {r : Region}
    (rpt : ProductResult base site s t answer) (args : ProductOperands c site s d x y)
    (scratch : (multiplicationFrame c.cpu).Disjoint r) (separate : (slot c.cpu d).Disjoint r) :
    ReadSame t.mem s.mem r := by
  have linkSeparate : (childReturn c.cpu).Disjoint r :=
    fun p h => scratch p ⟨child_return_in_multiplicationFrame c h.1, h.2⟩
  have save := (child_geometry (base := base) site args.stack).1
  intro p inside
  refine (rpt.frame p (fun h => ?_) (fun h => separate p ⟨result_region args ▸ h, inside⟩)).trans
    (call_keeps_region c site args.stack linkSeparate p inside)
  exact scratch p ⟨scratch_in_multiplicationFrame c (save ▸ h), inside⟩

theorem ProductResult.keeps_outside_frame {base : Val} {c : Invocation base} {site : Site}
    {s t : Cpu} {answer : Words} {d x y : Slot}
    (rpt : ProductResult base site s t answer) (args : ProductOperands c site s d x y)
    (prior : OutsideFrame c.cpu s.mem) : OutsideFrame c.cpu t.mem := by
  have save := (child_geometry (base := base) site args.stack).1
  intro p outside
  have room : ¬(childReturn c.cpu).Contains p := fun h => outside (child_link_in_frame c h)
  have link : innerStack s = (childReturn c.cpu).base :=
    (call_restores_address site base s).2.symm.trans (nested_stack site args.stack)
  have writeOutside : (entryState base site s).mem.read p = s.mem.read p := by
    change (s.mem.writeSize .q (innerStack s) _).read p = _
    rw [link]
    exact read_outside_write _ _ _ _ (Crypto.ARM64.Imported.caller_outside_delta _ (child_return_valid c) _ room)
  have stable := rpt.frame p (fun h => outside (child_save_in_frame c (save ▸ h)))
    (fun h => outside (slot_in_frame c d (result_region args ▸ h)))
  exact stable.trans (writeOutside.trans (prior p outside))

theorem ProductResult.keeps_registers {base : Val} {site : Site} {s t : Cpu} {answer : Words}
    (result : ProductResult base site s t answer) :
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
      t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
      t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 := by
  have kept (r : GPR) (different : GPR.rsp ≠ r) : (entryState base site s).regs.get r = s.regs.get r :=
    Regs.get_set_ne _ _ _ _ different
  exact ⟨result.result.rbx.trans (kept _ (by decide)), result.result.rbp.trans (kept _ (by decide)),
    result.result.r12.trans (kept _ (by decide)), result.result.r13.trans (kept _ (by decide)),
    result.result.r14.trans (kept _ (by decide)), result.result.r15.trans (kept _ (by decide))⟩

end Crypto.BlsFpPow.X86_64
