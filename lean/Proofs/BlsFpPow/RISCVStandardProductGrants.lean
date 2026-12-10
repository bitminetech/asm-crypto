import Proofs.BlsFpPow.RISCVStandardProductInputs

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpMul.RISCV64.StandardCall (CallGrants resultRegion leftRegion rightRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

theorem Window.slice {r : Region} (window : Window r) (off n : Nat)
    (aligned : off % 8 = 0) (fits : off + n ≤ r.bytes) (nonempty : 0 < n) : Window (regionSlice r off n) := by
  refine ⟨regionSlice_valid _ _ _ window.extent fits, ?_, window.ram.offset fits nonempty⟩
  have start := window.aligned
  change (r.base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Invocation.slotWindow {base : Addr} (c : Invocation base) (i : Slot) : Window (slot c.cpu i) :=
  c.stackWindow.slice (80 + 48 * i.val) 48 (by omega) (by change 80 + 48 * i.val + 48 ≤ 1008; have := i.isLt; omega) (by decide)

theorem Invocation.childWindow {base : Addr} (c : Invocation base) : Window (childStack c.cpu) :=
  c.stackWindow.slice 0 80 (by decide) (by change 80 ≤ 1008; decide) (by decide)

theorem Working.readable_stack {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s) :
    ∀ p, (fullStack c.cpu).Contains p → s.mem.canRead p 1 = true :=
  fun p h => w.reads p 1 (c.readableStack p h)

theorem Working.writable_stack {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s) :
    ∀ p, (fullStack c.cpu).Contains p → s.mem.canWrite p 1 = true := by
  intro p h
  rw [mem_write_stable w.perms]
  exact c.writableStack p h

set_option maxRecDepth 12000 in
theorem child_grants {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) : CallGrants (entryState base site s) := by
  let child := entryState base site s
  have memFields (cpu : CPU) (link target : Addr) : ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
  have memory : child.mem = s.mem := memFields s (returnAddress base site) (calleeBase base)
  obtain ⟨stack, result, left, right, pool⟩ := child_geometry c site args
  have readSlot (i : Slot) (p : Addr) (inside : (slot c.cpu i).Contains p) :=
    args.working.readable_stack p (slot_in_stack c i inside)
  have writeSlot (i : Slot) (p : Addr) (inside : (slot c.cpu i).Contains p) :=
    args.working.writable_stack p (slot_in_stack c i inside)
  have inStack (p : Addr) (h : (childStack c.cpu).Contains p) : (fullStack c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.stack_valid (by change 80 ≤ 1008; decide) p h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    change (Access.read ((leftRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [left, memory]
    exact ((c.slotWindow x).readable _ _ (readSlot x) off aligned fits).1
  · intro off aligned fits
    change (Access.read ((rightRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [right, memory]
    exact ((c.slotWindow y).readable _ _ (readSlot y) off aligned fits).1
  · intro off aligned fits
    change (Access.read ((constantRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [pool, memory]
    exact (c.pool.readable _ _ (fun p h => args.working.reads _ _ (c.readablePool p h)) off aligned fits).1
  · intro off aligned fits
    change (Access.write ((resultRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [result, memory]
    exact ((c.slotWindow d).writable _ _ (writeSlot d) off aligned fits).1
  · intro off aligned fits
    change (Access.read ((stackRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [stack, memory]
    exact (c.childWindow.readable _ _ (fun p h => args.working.readable_stack p (inStack p h)) off aligned
      (by change off + 8 ≤ 80; omega)).1
  · intro off aligned fits
    change (Access.write ((stackRegion child).base + BitVec.ofNat 64 off) .double).permitted child.mem = true
    rw [stack, memory]
    exact (c.childWindow.writable _ _ (fun p h => args.working.writable_stack p (inStack p h)) off aligned
      (by change off + 8 ≤ 80; omega)).1

end Crypto.BlsFpPow.RISCV64.Standard
